# Exact one-work-qubit threshold: proof outline

For a positive bath dimension m and an isometry V of size 6m by 3m, let Gamma transpose only the system labels and A=(V-V^Gamma)/2. We prove that the symmetric weight is at least p*=(3-2 sqrt(2))/6, and give equality at m=1. In the error reduction specified by the registered task, p* is the optimal squared worst-case purified distance.

## Uniform estimate
Write the skew blocks as A=[[0,B3,-B2],[-B3,0,B1],[B2,-B1,0]]. Set B=[B1 B2 B3], G=B* B, S=Tr_3 G (where * denotes adjoint). Direct multiplication gives A* A=I_3 tensor S-G^Gamma. Choose a rank-m orthogonal projection Q in ker B, possible since B has only 2m rows. Put R=Tr_3 Q, H=(I_3 tensor R)/2-Q^Gamma and K=H-I/2.

The block identities give 0<=R<=3I, tr R=m, tr K=-m, tr(H A* A)=0 and Tr_3(K^2)=I-(R-I)^2/4. Also I_3 tensor R-Q^Gamma is positive semidefinite: it is the Gram matrix of the skew-block construction applied to Q (using Q*Q=Q).

For 0<c<1/3 set s=1/(1+c), D=I+2cH, T=I_3 tensor (I-cR), Z=A-sV. Then D>=T>0. Since A is the Hilbert-Schmidt orthogonal projection of V, Re tr(V* A)=a=tr(A* A). Expanding the square and using V*V=I gives
```
a = 3ms - 2cs^2 tr K - 4cs Re tr(K V* Z) - tr(D Z* Z)
  <= 3ms + 2cms^2 - 4cs Re tr(K V* Z) - tr(T Z* Z).
```
Completing a positive weighted square with T and its inverse bounds the last two terms above by 4c^2 s^2 tr(T^-1 K^2). In an eigenbasis of R with eigenvalues r_j in [0,3] this trace is the sum of f_c(r_j)=[1-(r_j-1)^2/4]/(1-cr_j). The following exact scalar certificate holds:
```
1/(1-c) + c(r-1)/(1-c)^2 - f_c(r)
  = (1+c)(1-3c)(r-1)^2/[4(1-c)^2(1-cr)] >= 0.
```
Sum over j and use sum r_j=m. Substitution and simplification yield a<=m[1/(1-c)+2/(1+c)]. Choose c=3-2sqrt(2), giving a<=m(3/2+sqrt(2)). By orthogonality of the symmetric and skew parts, p(V)=1-a/(3m)>=p*.

## Attainment
For m=1 put t=sqrt(2)/2 and order the rows lexicographically by system and bath indices:
```
V0 = [[0,0,0],[0,0,-t],[0,0,t],[0,0,0],[0,-1,0],[1,0,0]].
```
The columns are orthonormal. The symmetric part has four nonzero entries of magnitude (1-t)/2, hence p(V0)=(1-t)^2/3=p*. The exact inequality p*>1/23328 follows, for example, from sqrt(2)<10/7.

All finite-dimensional algebraic steps are formalized in submission/Solution.lean, including candidate_mem and uniform_symmetric_bound. The original theorem wernerHolevoOneBitMinimum follows by least-element introduction.

The task's finite Clifford twirl converts this attained symmetric weight into the squared worst-case error of a finite simulator, including reference inputs. This reduction is part of the supplied task context, not an additional Lean theorem in this submission. The scope is the registered qutrit milestone only.

## Context
- Official statement and registered task package: https://openrsi.foundation/openrsi-physics/#commons/p/PC-6847.
- The record 1/23328 is taken from the official task's specialization of Alexander, arXiv:2612.02405 (the primary full text was not independently reopened during submission preparation).
- Graydon, Skanes-Norman and Wallman, https://arxiv.org/abs/2108.04200, prime-dimensional Clifford designs.
- Haagerup and Musat, https://arxiv.org/abs/1408.6476, factorizability of related qutrit channels.
