# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strong subadditivity of quantum subentropy (Zhang–Singh–Pati)

## Original statement

    Let $A$, $B$ and $C$ be finite-dimensional complex quantum systems. Let $\rho_{ABC}$ be any positive semidefinite trace-one operator on $A\otimes B\otimes C$. Its reduced states are $\rho_{AB}=\operatorname{Tr}_C\rho_{ABC}$, $\rho_{BC}=\operatorname{Tr}_A\rho_{ABC}$ and $\rho_B=\operatorname{Tr}_A\rho_{AB}$.
    
    For a density matrix with positive pairwise distinct eigenvalues $\lambda_1,\ldots,\lambda_n$, the subentropy $Q$ is given by
    $$Q(\rho)=-\sum_{i=1}^{n}\frac{\lambda_i^n\ln\lambda_i}{\prod_{j\ne i}(\lambda_i-\lambda_j)}.$$
    Use the continuous extension for repeated or zero eigenvalues.
    
    Does strong subadditivity hold for every such tripartite state?
    $$Q(\rho_{ABC})+Q(\rho_B)\le Q(\rho_{AB})+Q(\rho_{BC}).$$

## Source or original work

    Lin Zhang, Uttam Singh and Arun K. Pati, Average subentropy, coherence and entanglement of random mixed quantum states, arXiv:1510.08859v2 (11 December 2016). §7.1, pp. 13–14.

## Definitions and assumptions

    Let $A$, $B$ and $C$ be finite-dimensional complex quantum systems. Let $\rho_{ABC}$ be any positive semidefinite trace-one operator on $A\otimes B\otimes C$. Its reduced states are $\rho_{AB}=\operatorname{Tr}_C\rho_{ABC}$, $\rho_{BC}=\operatorname{Tr}_A\rho_{ABC}$ and $\rho_B=\operatorname{Tr}_A\rho_{AB}$.
