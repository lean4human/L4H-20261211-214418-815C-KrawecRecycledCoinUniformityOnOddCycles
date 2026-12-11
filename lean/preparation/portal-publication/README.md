# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniformity on odd cycles for Krawec’s recycled-coin quantum walk

## Original statement

    For every odd integer $d\ge 2$ and every vertex $n\in\mathbb{Z}/d\mathbb{Z}$, does the walk from the fixed initial state with memory parameter $\phi=6$ have uniform time-averaged position probabilities? With
    $$p_d(n,t)=\sum_{c_1,c_2\in\{\downarrow,\uparrow\}}\left|\langle n,c_1,c_2\mid U_d^t\mid\Psi_0\rangle\right|^2,$$
    the conjectured limit is
    $$\lim_{T\to\infty}\frac{1}{T}\sum_{t=1}^{T}p_d(n,t)=\frac{1}{d},\qquad T\in\mathbb{N}_{>0}.$$
    
    Krawec reported numerical checks for all odd $d\le 400$. His Theorem One gives the equivalent formulation with $\phi=0$ and coin state $\lvert\psi_d\rangle=\tfrac12(1,1,1,-1)^{\mathsf T}$ at vertex zero.

## Source or original work

    Walter O. Krawec, History Dependent Quantum Walk on the Cycle with an Unbalanced Coin, arXiv preprint 1411.6298v1, 23 November 2014. Published in Physica A, volume 428, 2015. DOI 10.1016/j.physa.2015.02.061. Section Three, subsection B, page fourteen, the paragraph describing the third possible behavior of the walk in panel D of Figure One. Krawec states the odd-cycle pattern as a numerical observation.

## Definitions and assumptions

    Let $d\ge 2$ be an odd integer and let the vertices be $\mathbb{Z}/d\mathbb{Z}$. Use the ordered two-coin basis $(\downarrow\downarrow,\downarrow\uparrow,\uparrow\downarrow,\uparrow\uparrow)$. Start at vertex zero with coin state $\lvert\psi_c\rangle=\tfrac12(1,1,1,1)^{\mathsf T}$, so that $\lvert\Psi_0\rangle=\lvert 0\rangle\otimes\lvert\psi_c\rangle$.
    
    Fix the memory parameter $\phi=6$. In one step, first apply the matrix
    $$C(\theta)=\begin{pmatrix}\cos\theta&\sin\theta\\\sin\theta&-\cos\theta\end{pmatrix}$$
    to the second coin. Use $\theta=\pi/4$ if the first coin is down and $\theta=\pi(1+6)/4$ if it is up. Next shift the position by $-1$ if the resulting second coin is down and by $+1$ if it is up, with positions taken modulo $d$. Finally swap the two coins. Write $U_d$ for this one-step operator.
