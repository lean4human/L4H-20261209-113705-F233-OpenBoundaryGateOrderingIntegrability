# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    García Fernández–Paletta–Retore’s integrability conjecture for every open-boundary gate ordering

## Original statement

    Consider an open spin chain of length $L\ge 2$ with local space $V=\mathbb C^D$. Let $P$ swap the two factors of $V\otimes V$ and write $\check R(u,v)=P R(u,v)$. Fix $\kappa\in\mathbb C$. On bond $(i,i+1)$ use the bulk gate $U_{i,i+1}=\check R_{i,i+1}(\kappa,-\kappa)$. Use $K^R_1(\kappa)$ at site $1$ and $\widetilde K^L_L(\kappa)=\operatorname{tr}_a(K^L_a(\kappa)\check R_{La}(\kappa,-\kappa))$ at site $L$. Write $M_\pi$ for the product in any ordering $\pi$ of these $L+1$ labelled gates, each occurring once per period. The rightmost factor acts first.
    
    For a fixed list of site inhomogeneities $\theta=(\theta_1,\ldots,\theta_L)$, set
    $$
    t(u;\theta)=\operatorname{tr}_a\!\left[
     K_a^L(u)R_{aL}(u,\theta_L)\cdots R_{a1}(u,\theta_1)
     K_a^R(u)R_{1a}(\theta_1,-u)\cdots R_{La}(\theta_L,-u)
    \right].
    $$
    Show that for every $\pi$ there are $\theta_i\in\{\kappa,-\kappa\}$ for all $i$ and a scalar $c\in\mathbb C\setminus\{0\}$ such that $M_\pi=c\,t(\kappa;\theta)$. If $[t(u;\theta),t(v;\theta)]=0$ for every $u,v\in\mathbb C$ at this same $\theta$, show that $[M_\pi,t(u;\theta)]=0$ for every $u\in\mathbb C$. This is integrability in the sense of §2.2.1.

## Source or original work

    Miguel García Fernández, Chiara Paletta and Ana L. Retore, Open-boundary integrable quantum circuits with different geometries, arXiv:2607.02093v1 (2 July 2026). DOI 10.48550/arXiv.2607.02093. The conjecture is in §3.1.2, p. 15, and restated in §5, p. 44. Eqs. (9)–(12), (27)–(28) and (54) specify the transfer matrix, the gates, the commutation condition and the normalization.

## Definitions and assumptions

    The $R$-matrix is a complex two-parameter family of operators on $V\otimes V$, and $K^R,K^L$ are complex one-parameter families on $V$. Assume $R(u,u)=g(u)P$ for all $u\in\mathbb C$, with $g(\kappa)$ and $g(-\kappa)$ nonzero so that the normalization in Eq. (54) is defined. The trace is over one auxiliary copy of $V$.
    
    In the paper’s Yang–Baxter setting the $R$- and $K$-matrices give a commuting family as in Eq. (12). The formulation takes this model property directly as the hypothesis for the commutation conclusion, and the transfer-matrix identity holds under regularity and the two nonzero scalar values alone. The Lean site count is $L=N+1$, with $1\le N$. It ranges over every $D\in\mathbb N$, including the degenerate case $D=0$.
