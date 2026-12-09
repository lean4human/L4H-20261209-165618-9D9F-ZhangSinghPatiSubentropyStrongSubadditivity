-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Subentropy.StrongSubadditivityRefutation

open D5.S3.Quantum.Subentropy.StrongSubadditivityRefutation (conjecture result)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hSSA
  unfold wishpool_target_prop at hSSA
  apply result
  unfold conjecture
  intro Q A B C _ _ _ _ _ _ rho
  let subentropy : ZhangSubentropy :=
    { value := @Q.value
      continuous := @Q.continuous
      invariant := @Q.invariant
      formula := @Q.formula }
  exact hSSA subentropy A B C rho
