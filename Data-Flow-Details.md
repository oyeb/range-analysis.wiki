#  Range Analysis
The `range` of a variable $v$ at a program point $p$ is the range $[L, R]$ of numeric values that it can assume.
This repo provides an implementation over [Soot](https://github.com/Sable/soot/ "Java Optimization Framework"), a Java Optimization Framework.

## Scope
We restrict ourselves to integers to avoid issues with the boundaries of ranges, specifically intervals with open end(s) and division. Integer division results are very well defined and are neither implementation nor hardware dependent.

# Data Flow Equations

## Data Flow values
$In_n$, $Out_n$ values are mappings $\mathbb{V}\text{ar} \to \hat{L}$. These data flow values are also called /context/, and denoted by $X$ in this document.

$$
\begin{align}
    In_n &= \begin{cases}
         \lbrace \langle\, y \mapsto \texttt{undef}\, \rangle\, |\: y \in \mathbb{V}\text{ar} \rbrace & \quad \text{if}\, n \,\text{is start} \\\\[0.5em]
         \displaystyle \bigsqcap_{p \:\in Pred(n)} In_p   & \quad \text{otherwise}
         \end{cases} \label{eq:in} \\\\[1em]
    Out_n &= f_n(In_n) \label{eq:out}
\end{align}
$$

## Flow Function
We define a Flow Function $f(X) : L \to L$ and a function $\text{eval}(e, X)$ that computes the =range= of expression $e$ in the context $X$.

$$
\begin{align}
f_n(X) &= \begin{cases}
       X \big[ u \mapsto (-\infty, \infty) \big] & \quad  u \in \mathbb{V}\text{ar}, u \;\text{is read from file} \\\\
       X \big[ u \mapsto [k, k] \big] & \quad  u \in \mathbb{V}\text{ar}, u = k, k\ \text{is constant} \\\\
       X \big[ u \mapsto X[v] \big] & \quad  u,v \in \mathbb{V}\text{ar}, u = v \\\\
       X \big[ u \mapsto \text{eval}(e, X) \big] & \quad  u \in \mathbb{V}\text{ar}, u = e, e \;\text{is an expression}
       \end{cases} \label{eq:flow}\\\\
\text{eval}(e, X) &= \begin{cases}
                  X[a] \oplus X[b] & \quad a,b \in \text{Opd}(e) \cap \mathbb{V}\text{ar}, \text{Op} = + \\\\
                  X[a] \ominus X[b] & \quad a,b \in \text{Opd}(e) \cap \mathbb{V}\text{ar}, \text{Op} = - \\\\
                  X[a] \otimes X[b] & \quad a,b \in \text{Opd}(e) \cap \mathbb{V}\text{ar}, \text{Op} = \times \\\\
                  X[a] \oslash X[b] & \quad a,b \in \text{Opd}(e) \cap \mathbb{V}\text{ar}, \text{Op} = \div \\\\
                  \end{cases} \label{eq:eval}
\end{align}
$$

##  Interval Operations
Interval arithmetic is surprisingly tricky, wrt. division and multiplication (9 cases!). [Popova](http://www.math.bas.bg/~epopova/papers/98EPopova-RNC.pdf "On the efficiency of interval multiplication algorithms") discusses ways to implement a fast interval multiplier in modern pipelined superscalar FPUs. [Here](http://www.csgnetwork.com/directintervalcalc.html) is a handy web interval arithmetic calculator to verify (my) implementations.

$$
\begin{align}
[a,b] \oplus [x,y] &= [a+x, b+y] \label{eq:oplus} \\\\
[a,b] \ominus [x,y] &= [a-y, b-x] \label{eq:ominus} \\\\
[a,b] \otimes [x,y] &= [\text{min}(ax, ay, bx, by),\ \text{max}(ax, ay, bx, by)] \label{eq:otimes} \\\\
[a,b] \oslash [x,y] &= \begin{cases}
                    [a, b] \otimes [1/y, 1/x] & \quad 0 \notin [x, y] \\\\
                    [-\infty, \infty] & \quad 0 \in [a, b] \wedge 0 \in [x, y] \\\\
                    [b/x, \infty] & \quad b < 0 \wedge y = 0 \\\\
                    [-\infty, b/y] \cup [b/x, \infty] & \quad b < 0 \wedge x < 0 < y \\\\
                    [-\infty, b/y] & \quad b < 0 \wedge x = 0 \\\\
                    [-\infty, a/x] & \quad a > 0 \wedge y = 0 \\\\
                    [-\infty, a/x] \cup [a/y, \infty] & \quad a > 0 \wedge x < 0 < y \\\\
                    [a/y, \infty] & \quad a > 0 \wedge x = 0 \\\\
                    \emptyset & \quad 0 \notin [a, b] \wedge c = d = 0
\end{cases} \label{eq:oslash}
\end{align}
$$

All interval arithmetic operations and algorithms are compiled in [Hickey et. al.](https://github.com/Sable/soot/ "Interval Arithmetic: From Principles To Implementation"). Additional operators can be defined such as exponentiation and logarithm.

## Component Lattice

### Range ($\mathcal{R}$)

A range is a tuple, $$(l, r) \equiv \lbrace a\ |\ a \in \mathbb{Z},\ l \le a \le r \rbrace, \quad l \le r\ \wedge\ l,r \in \mathbb{Z}$$

We will be _merging_ ranges in ref:eq:in, so we need to define a new _closed_ $\hat{\cup}$
operator for our analysis:
$$
\begin{equation} \label{eq:comp-lattice-union}
\begin{split}
a_1\  \hat{\cup}\ a_2 &= (l_1, r_1)\ \hat{\cup}\ (l_2, r_2)\\\\
                      &= \big( \text{min}(l_1, l_2),\; \text{max}(r_1, r_2) \big)
\end{split}
\end{equation}
$$

> This definition results in imprecision upon application of $\sqcap$ in Eq #1, but makes the result computable. If we were to use the natural and _precise_ $\cup$ (which gives a union of disjoint sets), the result of Eq #1 can become arbitrarily large.

Some boolean operators are also defined,
$$
\begin{equation}
a_1 \subseteq a_2 = (l_1 \ge l_2\ \wedge\ r_1 \le r_2), \quad a_1,a_2 \in \mathcal{R}
\label{eq:comp-lattice-subset}
\end{equation}
$$

### Component Set
$\mathcal{A}$ is the set of all ranges in $\mathbb{Z}$, *including* the range $\emptyset$ which acts like an `undef` in our analysis.

### The Lattice
$$\begin{equation} \hat{L} = (\mathcal{A}, \supseteq)  \label{eq:comp-lattice} \end{equation}$$
Thus, $\top$ is $\emptyset$ and $\bot$ is $(-\infty, \infty)$.

### Meet Operator
$$
\begin{equation}
a\ \hat{\sqcap}\ b = \hat{\cup} \quad a,b \in \mathcal{R}
\label{eq:comp-lattice-meet} \end{equation}
$$


## Soot
The best resources to `soot` are packaged with it in the `/tutorial` directory. Run `make` in it and enjoy the material. Alternatively, you could read their [wiki](https://github.com/Sable/soot/wiki/Tutorials "soot tutorials").

### `FlowSet` implementation
Most (simple) analyses compute 1 `bit` information about some code entity (variable or expression, etc). Constant Propagation computes $n$ `bit` information per variable and also has an unbounded flow function like Range Analysis.

For such analyses, a `HashMap` implementation suits best to represent `FlowSets` because we frequently lookup the computed information of other entities -- mere `use` or `def` doesn't serve us much. Since Java is weakly typed, I found it hard to implement a generic `HashMapFlowSet` and just went ahead with a much simpler `RangeFlowSet`.

Only the `union (RangeFlowSet other, RangeFlowSet dest)` method is implemented, the others are never used.


### `Range`
We define a `Range` object. An instance is created at the following locations in code (which is being analysed)
- Assignments (constant, expression, other local)
- Read from `stdin`
