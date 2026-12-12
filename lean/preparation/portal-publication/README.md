# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniform finite-preparation certification at the white-noise boundary

## Original statement

    For each nonclassical finite-outcome POVM $M=(M_b)_{b=1}^{m}$ on $\mathbb C^d$, does there exist a single finite family of density matrices $\rho_1,\ldots,\rho_n$, with real coefficients $w_{ab}$ and a real bound $c$, such that the same preparations and inequality work for the entire white-noise family
    $$
    M_b^{(\eta)}=\eta M_b+(1-\eta)\frac{\operatorname{Tr}(M_b)}{d}I,\qquad 0\leq\eta\leq1?
    $$
    For every $\eta$ in this interval, the inequality $\sum_{a,b}w_{ab}p_{ab}\leq c$ must hold for every noncontextual table for the chosen preparations and the effects of $M^{(\eta)}$. Whenever $M^{(\eta)}$ is nonclassical, its Born table $p_{ab}^{(\eta)}=\operatorname{Re}\operatorname{Tr}(\rho_a M_b^{(\eta)})$ must strictly violate that inequality. The preparations, coefficients and bound may depend on $M$ and must work arbitrarily close to its classical boundary.

## Source or original work

    Yujie Zhang, Yìlè Yı̄ng and David Schmid, Quantifiers and witnesses for the nonclassicality of measurements and of states, Quantum, 2026. Version three of the arXiv preprint. Printed and PDF page ten, Section Four dot Three, Example Four and the paragraph immediately before Conjecture One.

## Definitions and assumptions

    The dimension $d$ and outcome count $m$ are positive integers. The effects satisfy $M_b\succeq 0$ and $\sum_b M_b=I$. Each density matrix satisfies $\rho\succeq 0$ and $\operatorname{Tr}(\rho)=1$.
    
    For a family of preparations $(\rho_a)_a$ and a measurement with effects $(E_b)_b$, a table is noncontextual if there is one discrete ontological model with ontic set $\Lambda$, nonnegative preparation weights $\mu_{a\lambda}$ and nonnegative responses $\xi_{\lambda b}$. The weights have summable total one for each preparation, the responses sum to one over outcomes for each ontic state, and $p_{ab}=\sum_{\lambda\in\Lambda}\mu_{a\lambda}\xi_{\lambda b}$. For every ontic state $\lambda$, the model respects every real preparation identity $\sum_a\alpha_a\rho_a=0$ with finite support and every real effect identity $\sum_b\beta_b E_b=0$. This means $\sum_a\alpha_a\mu_{a\lambda}=0$ and $\sum_b\beta_b\xi_{\lambda b}=0$, respectively.
    
    A measurement is classical when a single such model reproduces its Born table with all density matrices as the preparation family. A measurement is nonclassical when no such model exists.
