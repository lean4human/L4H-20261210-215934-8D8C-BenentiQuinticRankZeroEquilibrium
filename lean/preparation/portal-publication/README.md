# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rank-zero equilibrium of the Benenti quintic zero fiber

## Original statement

    Determine all rank-zero equilibria on $X$ and classify their nondegeneracy and Williamson type. C2 predicts a unique saddle–saddle equilibrium for the potential illustrated in Figure 3.
    
    Prove the following classification of the stated quintic family. The only rank-zero equilibrium on $X$ is $(u,v,p_u,p_v)=(a+b,ab,0,0)$. In linear symplectic coordinates $(q_a,q_b,\pi_a,\pi_b)$ on the tangent space there, the quadratic parts of $H$ and $F$ are two linearly independent combinations of
    $$E_a=\tfrac12(\pi_a^2-\varepsilon_a q_a^2),\qquad E_b=\tfrac12(\pi_b^2-\varepsilon_b q_b^2),\qquad
    \varepsilon_a=\operatorname{sgn}\bigl(k(a-c)\bigr),\qquad \varepsilon_b=\operatorname{sgn}\bigl(k(b-c)\bigr).$$
    Each positive sign gives one hyperbolic block and each negative sign gives one elliptic block. This yields the saddle–saddle type in the Figure 3 case, where the two double roots are approached through intervals of real separated motion.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 2026. Section 3, Example 3.2, Problem 3, P2 on p. 23 and C2 on p. 24. Equations (25) and (26) on p. 22.

## Definitions and assumptions

    Consider Example 3.2 with $n=1$ and $N=2$ on the full real cotangent bundle $T^*\mathbb R^2$, with canonical companion coordinates $(u,v,p_u,p_v)$ and symplectic form $du\wedge dp_u+dv\wedge dp_v$. Let $R$ be a real polynomial of degree five with two distinct real double roots. Write
    $$R(s)=k(s-a)^2(s-b)^2(s-c),\qquad k\ne0,\quad a<b,\quad c\notin\{a,b\}.$$
    The order $a<b$ labels the double roots. Let $A(u,v)s+B(u,v)$ be the remainder of $R(s)$ upon division by $s^2-us+v$. Define the companion-coordinate extensions of the Hamiltonian and its commuting first integral by
    $$H=-p_up_v-\tfrac12up_v^2-\tfrac12 A(u,v),\qquad F=\tfrac12\bigl(p_u^2+2up_up_v+(u^2-v)p_v^2-B(u,v)\bigr).$$
    These give equations (25) and (26) in the separated chart $u=x+y$, $v=xy$, $p_x=p_u+yp_v$, $p_y=p_u+xp_v$ with $x\ne y$. The polynomial formulas define both functions on the entire real phase space, including $u^2=4v$ and $u^2<4v$. Set $X=\{H=F=0\}$. A rank-zero equilibrium on $X$ is a point in $X$ where $dH=dF=0$.
