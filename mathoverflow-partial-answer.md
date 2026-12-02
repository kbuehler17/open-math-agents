**Partial answer: no such space is first-countable, and none is countable.**

Assume $X$ satisfies the first condition (the intersection of any two compact sets is compact). Let $(K_i)_{i\in I}$ be a nonempty family of compact sets and $E=\bigcap_i K_i$.

**Lemma (trap).** If $A$ is compact and $A\cap K_n\subseteq E$ for some $n$, then $A\cap E$ is compact.
*Proof.* $A\cap E=A\cap K_n$. $\square$

**Theorem 1.** If $X$ is first-countable, then $E$ is compact.
*Proof.* If not, there is an ultrafilter $\mathcal W\ni E$ with no limit in $E$. Fix $i_0$; since $K_{i_0}$ is compact, $\mathcal W\to p$ for some $p\in K_{i_0}\setminus E$, so $p\notin K_n$ for some $n$. Let $V_1\supseteq V_2\supseteq\cdots$ be a neighbourhood base at $p$, and for each $y\in E$ pick an open $O_y\ni y$ with $O_y\notin\mathcal W$. Choose recursively $y_k\in (E\cap V_k)\setminus(O_{y_1}\cup\dots\cup O_{y_{k-1}})$; this set lies in $\mathcal W$, so it is nonempty. Then $y_k\to p$, so $D\cup\{p\}$ is compact, where $D=\{y_k\}$. By the lemma, $D$ is compact. But $\{O_{y_k}\}$ is an open cover of $D$ with $y_{m+1}\notin O_{y_1}\cup\dots\cup O_{y_m}$, so it has no finite subcover. $\square$

**Theorem 2.** If $X$ is countable, then $E$ is compact.
*Proof.* If not, since $E$ is countable there are open sets $U_1\subseteq U_2\subseteq\cdots$ covering $E$ and points $x_k\in E\setminus U_k$. Put $D=\{x_k\}$. Each $U_m\cap D$ is finite, so $D$ is infinite and no infinite subset of $D$ is compact.

*Claim.* For infinite $A\subseteq D$ and $s\notin E$ there is an open $O\ni s$ with $A\setminus O$ infinite. Otherwise $A\cup\{s\}$ is compact, and the lemma (with $s\notin K_n$) makes $A$ compact.

Enumerate $X\setminus E=\{s_1,s_2,\dots\}$ and use the claim to build infinite sets $D=A_0\supseteq A_1\supseteq\cdots$ and open $O_j\ni s_j$ with $A_j\cap O_j=\emptyset$. Pick $z_k\in A_k\setminus U_k$. The sequence $(z_k)$ lies in the compact set $K_{i_0}$, so it has a cluster point $q$. If $q\in E$ then $q\in U_m$ for some $m$, but $z_k\notin U_m$ for $k\ge m$. If $q=s_j$ then $z_k\notin O_j$ for $k\ge j$. Contradiction. $\square$

**Remarks.**
- The same lemma shows no Alexandrov-discrete space works.
- So an example, if one exists, is uncountable, not first-countable and not Alexandrov-discrete. I do not know whether one exists.
- Both theorems give compactness of *arbitrary* nonempty intersections, not only countable ones.
- These statements are formalized in Lean 4 with Mathlib (no `sorry`): [link to repository].

*Disclosure: the arguments were found with AI assistance and then machine-checked in Lean.*
