import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra

/-- Finite complex density matrices, with the topology inherited from matrices. -/
abbrev ZhangDensityState (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {rho : CStarMatrix ι ι ℂ // 0 ≤ rho ∧ Matrix.trace rho = 1}

private noncomputable def zhangPartialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d => ∑ a, joint (a, b) (a, d)

private noncomputable def zhangPartialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

private theorem zhangTracePartialTraceLeft {A B : Type*} [Fintype A] [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (zhangPartialTraceLeft joint) = Matrix.trace joint := by
  simp only [Matrix.trace, Matrix.diag_apply, zhangPartialTraceLeft]
  exact (Fintype.sum_prod_type_right fun p : A × B => joint p p).symm

private theorem zhangTracePartialTraceRight {A B : Type*} [Fintype A] [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) :
    Matrix.trace (zhangPartialTraceRight joint) = Matrix.trace joint := by
  simp only [Matrix.trace, Matrix.diag_apply, zhangPartialTraceRight]
  exact (Fintype.sum_prod_type fun p : A × B => joint p p).symm

private theorem zhangPartialTraceLeftPosSemidef {A B : Type*} [Fintype A]
    {joint : Matrix (A × B) (A × B) ℂ} (h : joint.PosSemidef) :
    (zhangPartialTraceLeft joint).PosSemidef := by
  have hsum : zhangPartialTraceLeft joint =
      ∑ a : A, joint.submatrix (fun b => (a, b)) (fun b => (a, b)) := by
    ext b d
    simp [zhangPartialTraceLeft, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum _ (fun a _ => h.submatrix (fun b => (a, b)))

private theorem zhangPartialTraceRightPosSemidef {A B : Type*} [Fintype B]
    {joint : Matrix (A × B) (A × B) ℂ} (h : joint.PosSemidef) :
    (zhangPartialTraceRight joint).PosSemidef := by
  have hsum : zhangPartialTraceRight joint =
      ∑ b : B, joint.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
    ext a c
    simp [zhangPartialTraceRight, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum _ (fun b _ => h.submatrix (fun a => (a, b)))

/-- Trace out the left factor. -/
noncomputable def zhangMarginalLeft {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (rho : ZhangDensityState (A × B)) :
    ZhangDensityState B := by
  refine ⟨CStarMatrix.ofMatrix (zhangPartialTraceLeft rho.1), ?_, ?_⟩
  · apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    apply Matrix.PosSemidef.nonneg
    apply zhangPartialTraceLeftPosSemidef
    exact Matrix.nonneg_iff_posSemidef.mp
      (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm rho.2.1)
  · exact (zhangTracePartialTraceLeft rho.1).trans rho.2.2

/-- Trace out the right factor. -/
noncomputable def zhangMarginalRight {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (rho : ZhangDensityState (A × B)) :
    ZhangDensityState A := by
  refine ⟨CStarMatrix.ofMatrix (zhangPartialTraceRight rho.1), ?_, ?_⟩
  · apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    apply Matrix.PosSemidef.nonneg
    apply zhangPartialTraceRightPosSemidef
    exact Matrix.nonneg_iff_posSemidef.mp
      (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm rho.2.1)
  · exact (zhangTracePartialTraceRight rho.1).trans rho.2.2

/-- Regroup the coordinate labels so that tracing out `A` retains `B × C`. -/
noncomputable def zhangReassocState {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (rho : ZhangDensityState ((A × B) × C)) : ZhangDensityState (A × (B × C)) := by
  let e := (Equiv.prodAssoc A B C).symm
  refine ⟨CStarMatrix.ofMatrix (rho.1.submatrix e e), ?_, ?_⟩
  · apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    exact ((Matrix.nonneg_iff_posSemidef.mp
      (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm rho.2.1)).submatrix e).nonneg
  · exact (e.sum_comp (fun i => rho.1 i i)).trans rho.2.2

/-- The spectral formula of §7.1, extended continuously throughout the density states. -/
structure ZhangSubentropy where
  value : {ι : Type} → [Fintype ι] → [DecidableEq ι] → ZhangDensityState ι → ℝ
  continuous : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Continuous (@value ι _ _)
  invariant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (rho sigma : ZhangDensityState ι) (U : Matrix.unitaryGroup ι ℂ),
    CStarMatrix.ofMatrix.symm rho.1 =
      (U : Matrix ι ι ℂ) * CStarMatrix.ofMatrix.symm sigma.1 * star (U : Matrix ι ι ℂ) →
    value rho = value sigma
  formula : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (rho : ZhangDensityState ι) (p : ι → ℝ),
    CStarMatrix.ofMatrix.symm rho.1 = Matrix.diagonal (fun i => (p i : ℂ)) →
    (∀ i, 0 < p i) → (∑ i, p i = 1) → Function.Injective p →
    value rho = -(∑ i, p i ^ Fintype.card ι * Real.log (p i) /
      (∏ j ∈ Finset.univ.erase i, (p i - p j)))

/-- The proposed strong subadditivity inequality of Zhang, Singh and Pati. -/
def wishpool_target_prop : Prop :=
  ∀ Q : ZhangSubentropy,
  ∀ (A B C : Type) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (rho : ZhangDensityState ((A × B) × C)),
    Q.value rho + Q.value (zhangMarginalLeft (zhangMarginalRight rho)) ≤
      Q.value (zhangMarginalRight rho) + Q.value (zhangMarginalLeft (zhangReassocState rho))
