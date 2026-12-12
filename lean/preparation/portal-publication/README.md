# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hivert–Scott Conjecture 7.9 on the Okada regular-trace discriminant

## Original statement

    Let $L_a$ denote left multiplication by $a$ on the Okada algebra $O_N(X,Y)$. In the permutation-word basis $(E_\sigma)_{\sigma\in\mathfrak{S}_N}$ define the regular-trace Gram matrix by
    $$G_N(\sigma,\tau)=\operatorname{tr}(L_{E_\sigma}L_{E_\tau}).$$
    For a rank-$N$ Fibonacci set $S$, let $M(S)$ be the set of Okada half arc-diagrams whose propagating label set is $S$. Write $V^S$ for the cell module with basis $M(S)$, and let $G_N^S=(\varphi^S(H,K))_{H,K\in M(S)}$ be the Gram matrix of its cellular bilinear form. The form is specified by
    $$E_{H\bowtie H}\cdot K=\varphi^S(H,K)H,$$
    where $\bowtie$ glues two halves along equal propagating labels and $\cdot$ denotes the cell module action.
    
    Determine whether the following exact identity holds for every choice of rank, field and parameters:
    $$\det G_N=\prod_{S\in\mathcal F_N}(\det G_N^S)^{2|M(S)|}.$$
    Here $\mathcal F_N$ comprises all rank-$N$ Fibonacci sets, and $|M(S)|=\dim V^S$ is the number of saturated chains ending at the Fibonacci word $\operatorname{Fib}(S)$.

## Source or original work

    Florent Hivert and Jeanne Scott, Diagrammatic Okada monoid and cellularity of the Okada algebra, arXiv:2609.01440v1 (1 September 2026). §7.2, Conjecture 7.9, p. 60 (the paragraph immediately preceding it defines the regular-trace Gram matrix).

## Definitions and assumptions

    Let $N\geq 1$ be an integer and $\mathbb K$ an arbitrary field. Choose parameters $X=(x_1,\ldots,x_{N-1})$ and $Y=(y_1,\ldots,y_{N-2})$ in $\mathbb K$, with empty tuples when the upper index is too small. The unital associative algebra $O_N(X,Y)$ is presented over $\mathbb K$ by generators $E_1,\ldots,E_{N-1}$ and relations
    $$E_i^2=x_iE_i,\quad E_iE_j=E_jE_i\ (|i-j|\geq 2),\quad E_{i+1}E_iE_{i+1}=y_iE_{i+1}.$$
    Use the permutation-word basis of Definition 3.4, writing $c_i=\#\{j<i:\sigma^{-1}(j)>\sigma^{-1}(i)\}$ and $E_\sigma=\prod_{i=1}^N(E_{i-1}E_{i-2}\cdots E_{i-c_i})$ in increasing order of $i$, with the factor interpreted as $1$ for $c_i=0$.
    
    A rank-$N$ Fibonacci set is a subset $S=\{s_1<\cdots<s_k\}\subseteq\{1,\ldots,N\}$ with $k\equiv N\pmod 2$ and $s_i\equiv i\pmod 2$. An Okada arc-diagram is a noncrossing matching of the two boundaries, each with $N$ vertices indexed from bottom to top. Each arc with endpoints of absolute indices $a,b$ has an integer label between $1$ and $\min(a,b)$, of the same parity as $\min(a,b)$. Labels increase strictly under nesting from the outer to the inner arc. A half arc-diagram is a cut half of such a diagram, and its propagating labels are the labels of the arcs cut by the middle line. The diagram basis element $E_D$ is $E_{\sigma(D)}$ under the monoid bijection of Corollary 3.61. The cell action is obtained by diagram multiplication, keeping the output half only when its propagating label set is $S$, as in Equation (35). All specializations of $X,Y$ are permitted.

## Source attribution

Authors: Florent Hivert, Jeanne Scott

Location: arXiv:2609.01440v1, §7.2, Conjecture 7.9, p. 60.

Hivert and Scott posed the exact identity in Conjecture 7.9. The fixed TrureTuring declaration D5.S0.Certificates.Combinatorics.OkadaDiscriminantRefutation.result refutes this identity at rank three over the rationals, where the regular-trace determinant is −16 and the product of cell Gram determinants is 1.

Previous manuscript commit: `a9394e543a9b14f2be8e4dd396ca88f7fc3ee1ef`

## 中文题面

记 $L_a$ 为 Okada 代数 $O_N(X,Y)$ 上由 $a$ 给出的左乘算子。在排列词基 $(E_\sigma)_{\sigma\in\mathfrak{S}_N}$ 中定义正则迹的 Gram 矩阵
$$G_N(\sigma,\tau)=\operatorname{tr}(L_{E_\sigma}L_{E_\tau}).$$
对于秩为 $N$ 的 Fibonacci 集 $S$，令 $M(S)$ 为传播弧标签集恰为 $S$ 的 Okada 半弧图组成的集合。记 $V^S$ 为以 $M(S)$ 为基的胞腔模，$G_N^S=(\varphi^S(H,K))_{H,K\in M(S)}$ 为其胞腔双线性型的 Gram 矩阵。该双线性型由下式确定
$$E_{H\bowtie H}\cdot K=\varphi^S(H,K)H.$$
其中 $\bowtie$ 表示沿相同的传播弧标签粘合两个半弧图，$\cdot$ 表示胞腔模作用。

判断以下精确等式是否对所有上述秩、域和参数成立
$$\det G_N=\prod_{S\in\mathcal F_N}(\det G_N^S)^{2|M(S)|}.$$
这里 $\mathcal F_N$ 是所有秩为 $N$ 的 Fibonacci 集组成的集合，$|M(S)|=\dim V^S$ 等于终止于 Fibonacci 词 $\operatorname{Fib}(S)$ 的饱和链数。
