import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

open Matrix Module

variable (N : ℕ) (𝕂 : Type) [Field 𝕂]

/-- The three oriented pairs of defining relations in Definition 1.2. -/
def OkadaDiscriminantTarget.definingPairs
    (X : Fin (N-1) → 𝕂) (Y : Fin (N-2) → 𝕂)
    (a b : FreeAlgebra 𝕂 (Fin (N-1))) : Prop :=
  (∃ i : Fin (N-1),
    a = FreeAlgebra.ι 𝕂 i * FreeAlgebra.ι 𝕂 i ∧
    b = X i • FreeAlgebra.ι 𝕂 i) ∨
  (∃ (i j : Fin (N-1)) (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val),
    a = FreeAlgebra.ι 𝕂 i * FreeAlgebra.ι 𝕂 j ∧
    b = FreeAlgebra.ι 𝕂 j * FreeAlgebra.ι 𝕂 i) ∨
  (∃ (i : Fin (N-2)) (h : i.val + 1 < N-1),
    a = FreeAlgebra.ι 𝕂 ⟨i.val+1,h⟩ * FreeAlgebra.ι 𝕂 ⟨i.val,by omega⟩ *
      FreeAlgebra.ι 𝕂 ⟨i.val+1,h⟩ ∧
    b = Y i • FreeAlgebra.ι 𝕂 ⟨i.val+1,h⟩)

variable (R : FreeAlgebra 𝕂 (Fin (N-1)) → FreeAlgebra 𝕂 (Fin (N-1)) → Prop)

abbrev OkadaDiscriminantTarget.Presented := RingQuot R

/-- Number of smaller values appearing after v in the permutation. -/
noncomputable def OkadaDiscriminantTarget.iota {n : ℕ}
    (π : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => w < v ∧ π.symm v < π.symm w).card

noncomputable def OkadaDiscriminantTarget.generator (i : Fin (N-1)) :
    OkadaDiscriminantTarget.Presented N 𝕂 R :=
  RingQuot.mkAlgHom 𝕂 R (FreeAlgebra.ι 𝕂 i)

noncomputable def OkadaDiscriminantTarget.lexmin (σ : Equiv.Perm (Fin N)) : List (Fin (N-1)) :=
  (List.finRange N).flatMap fun i =>
    ((List.finRange i.val).reverse.filter fun j => i.val - OkadaDiscriminantTarget.iota σ i ≤ j.val).map
      fun j => ⟨j.val,by omega⟩

noncomputable def OkadaDiscriminantTarget.lexElement
    (σ : Equiv.Perm (Fin N)) : OkadaDiscriminantTarget.Presented N 𝕂 R :=
  ((OkadaDiscriminantTarget.lexmin N σ).map (OkadaDiscriminantTarget.generator N 𝕂 R)).prod

noncomputable def OkadaDiscriminantTarget.regularGram :
    Matrix (Equiv.Perm (Fin N)) (Equiv.Perm (Fin N)) 𝕂 :=
  fun σ τ => LinearMap.trace 𝕂 (OkadaDiscriminantTarget.Presented N 𝕂 R)
    (Algebra.lmul 𝕂 _ (OkadaDiscriminantTarget.lexElement N 𝕂 R σ) *
      Algebra.lmul 𝕂 _ (OkadaDiscriminantTarget.lexElement N 𝕂 R τ))

/-- Rank N Fibonacci sets, encoded with indices starting at zero. -/
abbrev OkadaDiscriminantTarget.IsFibonacciSet (S : Finset (Fin N)) : Prop :=
  S.card % 2 = N % 2 ∧
    ∀ s ∈ S, (s.val+1) % 2 = (((S.filter fun t => t < s).card)+1) % 2

abbrev OkadaDiscriminantTarget.FibonacciSet := { S : Finset (Fin N) // OkadaDiscriminantTarget.IsFibonacciSet N S }

/-- An involution records paired vertices, with fixed points for propagating arcs.
The second map records the label at each vertex, using indices starting at zero. -/
abbrev OkadaDiscriminantTarget.HalfData (N : ℕ) := (Fin N → Fin N) × (Fin N → Fin N)

abbrev OkadaDiscriminantTarget.HalfValid (H : OkadaDiscriminantTarget.HalfData N) : Prop :=
  (∀ i, H.1 (H.1 i) = i) ∧
  (∀ i, H.2 (H.1 i) = H.2 i) ∧
  (∀ i, H.2 i ≤ i ∧ (H.2 i).val % 2 = (min i (H.1 i)).val % 2) ∧
  (∀ i j, i < H.1 i → H.1 j = j → ¬ (i < j ∧ j < H.1 i)) ∧
  (∀ i j, i < H.1 i → j < H.1 j → i < j → j < H.1 i → H.1 j < H.1 i) ∧
  (∀ i j, i < H.1 i → j < H.1 j → i < j → H.1 j < H.1 i → H.2 i < H.2 j) ∧
  (∀ i j, H.1 i = i → j < H.1 j → i < j → H.2 i < H.2 j) ∧
  (∀ i j, H.1 i = i → H.1 j = j → i < j → H.2 i < H.2 j)

abbrev OkadaDiscriminantTarget.HalfDiagram (N : ℕ) := { H : OkadaDiscriminantTarget.HalfData N // OkadaDiscriminantTarget.HalfValid N H }

noncomputable def OkadaDiscriminantTarget.propagatingIndices (H : OkadaDiscriminantTarget.HalfDiagram N) : Finset (Fin N) :=
  Finset.univ.filter fun i => H.val.1 i = i

noncomputable def OkadaDiscriminantTarget.propagatingLabels (H : OkadaDiscriminantTarget.HalfDiagram N) : Finset (Fin N) :=
  (OkadaDiscriminantTarget.propagatingIndices N H).image H.val.2

abbrev OkadaDiscriminantTarget.Diagram (N : ℕ) := { HK : OkadaDiscriminantTarget.HalfDiagram N × OkadaDiscriminantTarget.HalfDiagram N //
  OkadaDiscriminantTarget.propagatingLabels N HK.1 = OkadaDiscriminantTarget.propagatingLabels N HK.2 }

noncomputable def OkadaDiscriminantTarget.glue (H K : OkadaDiscriminantTarget.HalfDiagram N)
    (h : OkadaDiscriminantTarget.propagatingLabels N H = OkadaDiscriminantTarget.propagatingLabels N K) : OkadaDiscriminantTarget.Diagram N := ⟨(H,K),h⟩

/-- Signed endpoints and a positive label. -/
abbrev OkadaDiscriminantTarget.Arc := ℤ × ℕ × ℤ

noncomputable def OkadaDiscriminantTarget.hasArc (arcs : List OkadaDiscriminantTarget.Arc) (i : ℤ) (label : ℕ) (j : ℤ) : Bool :=
  arcs.any fun a => a.2.1 == label &&
    ((a.1 == i && a.2.2 == j) || (a.1 == j && a.2.2 == i))

noncomputable def OkadaDiscriminantTarget.diagramArcs (D : OkadaDiscriminantTarget.Diagram N) : List OkadaDiscriminantTarget.Arc :=
  let H := D.val.1
  let K := D.val.2
  let left := (List.finRange N).filterMap fun i =>
    if i < H.val.1 i then some ((i.val+1:ℤ), (H.val.2 i).val+1, ((H.val.1 i).val+1:ℤ))
    else none
  let right := (List.finRange N).filterMap fun i =>
    if i < K.val.1 i then some (-((i.val+1:ℕ):ℤ), (K.val.2 i).val+1,
      -(((K.val.1 i).val+1:ℕ):ℤ)) else none
  let propagating := (List.finRange N).filterMap fun i =>
    if H.val.1 i = i then
      let j := ((List.finRange N).find? fun j =>
        K.val.1 j = j ∧ K.val.2 j = H.val.2 i).getD i
      some ((i.val+1:ℤ),(H.val.2 i).val+1,-((j.val+1:ℕ):ℤ))
    else none
  left ++ right ++ propagating

/-- Recursive right factorization from Proposition 3.56 and Proposition 3.57. -/
noncomputable def OkadaDiscriminantTarget.flattenWord : ℕ → List OkadaDiscriminantTarget.Arc → List ℕ
  | 0, _ => []
  | n+1, arcs =>
    let top : ℤ := (n+1:ℕ)
    if OkadaDiscriminantTarget.hasArc arcs top (n+1) (-top) then
      OkadaDiscriminantTarget.flattenWord n (arcs.filter fun a => !OkadaDiscriminantTarget.hasArc [a] top (n+1) (-top))
    else
      let d : ℕ := ((List.range (n+1)).filter fun (d : ℕ) => 0 < d &&
        OkadaDiscriminantTarget.hasArc arcs (-(d:ℤ)) d (-((d+1:ℕ):ℤ))).foldl max 0
      let flat : ℤ → ℤ := fun t =>
        if t = top then -(n:ℤ)
        else if t < 0 ∧ d+2 ≤ t.natAbs then -((t.natAbs-2:ℕ):ℤ)
        else t
      OkadaDiscriminantTarget.flattenWord n ((arcs.filter fun a =>
        !OkadaDiscriminantTarget.hasArc [a] (-(d:ℤ)) d (-((d+1:ℕ):ℤ))).map fun a =>
          (flat a.1,a.2.1,flat a.2.2)) ++
        ((List.range n).reverse.map (fun i => i+1)).filter (fun i => d ≤ i)

noncomputable def OkadaDiscriminantTarget.diagramElement (D : OkadaDiscriminantTarget.Diagram N) :
    OkadaDiscriminantTarget.Presented N 𝕂 R :=
  ((OkadaDiscriminantTarget.flattenWord N (OkadaDiscriminantTarget.diagramArcs N D)).map fun i =>
    if h : 0 < i ∧ i < N then OkadaDiscriminantTarget.generator N 𝕂 R ⟨i-1,by omega⟩ else 0).prod

-- Coordinates in the diagram basis, with the same totalization as the fixed Lean declaration.
open scoped Classical in
noncomputable def OkadaDiscriminantTarget.diagramCoefficient
    (D : OkadaDiscriminantTarget.Diagram N) (z : OkadaDiscriminantTarget.Presented N 𝕂 R) : 𝕂 :=
  if h : Function.Bijective (Fintype.linearCombination 𝕂 (OkadaDiscriminantTarget.diagramElement N 𝕂 R)) then
    (LinearEquiv.ofBijective (Fintype.linearCombination 𝕂 (OkadaDiscriminantTarget.diagramElement N 𝕂 R)) h).symm z D else 0

abbrev OkadaDiscriminantTarget.CellHalf (S : OkadaDiscriminantTarget.FibonacciSet N) :=
  { H : OkadaDiscriminantTarget.HalfDiagram N // OkadaDiscriminantTarget.propagatingLabels N H = S.val }

-- Enumerate the same subtype by filtering the finite type of half diagrams.
noncomputable local instance cellHalfFintype (S : OkadaDiscriminantTarget.FibonacciSet N) :
    Fintype (OkadaDiscriminantTarget.CellHalf N S) :=
  @Subtype.fintype (OkadaDiscriminantTarget.HalfDiagram N)
    (fun H => OkadaDiscriminantTarget.propagatingLabels N H = S.val)
    (fun H => Finset.decidableEq (OkadaDiscriminantTarget.propagatingLabels N H) S.val)
    (by classical exact inferInstance)

/-- The cell module action given by the coefficients retaining the prescribed right half. -/
noncomputable def OkadaDiscriminantTarget.cellAction
    (S : OkadaDiscriminantTarget.FibonacciSet N) (z : OkadaDiscriminantTarget.Presented N 𝕂 R) (v : OkadaDiscriminantTarget.CellHalf N S → 𝕂) :
    OkadaDiscriminantTarget.CellHalf N S → 𝕂 := fun H =>
  ∑ K, v K * OkadaDiscriminantTarget.diagramCoefficient N 𝕂 R
    (OkadaDiscriminantTarget.glue N H.val K.val (H.prop.trans K.prop.symm))
    (z * OkadaDiscriminantTarget.diagramElement N 𝕂 R (OkadaDiscriminantTarget.glue N K.val K.val rfl))

-- The scalar specified by the action equation of Definition 7.7, totalized by zero.
open scoped Classical in
noncomputable def OkadaDiscriminantTarget.cellForm
    (S : OkadaDiscriminantTarget.FibonacciSet N) (H K : OkadaDiscriminantTarget.CellHalf N S) : 𝕂 :=
  if h : ∃ c : 𝕂, OkadaDiscriminantTarget.cellAction N 𝕂 R S
      (OkadaDiscriminantTarget.diagramElement N 𝕂 R (OkadaDiscriminantTarget.glue N H.val H.val rfl)) (Pi.single K 1) =
      c • Pi.single H 1 then Classical.choose h else 0

noncomputable def OkadaDiscriminantTarget.cellGram (S : OkadaDiscriminantTarget.FibonacciSet N) :
    Matrix (OkadaDiscriminantTarget.CellHalf N S) (OkadaDiscriminantTarget.CellHalf N S) 𝕂 := OkadaDiscriminantTarget.cellForm N 𝕂 R S

def OkadaDiscriminantTarget.identity : Prop :=
  Matrix.det (OkadaDiscriminantTarget.regularGram N 𝕂 R) =
    ∏ S : OkadaDiscriminantTarget.FibonacciSet N,
      (Matrix.det (OkadaDiscriminantTarget.cellGram N 𝕂 R S)) ^
        (2 * Fintype.card (OkadaDiscriminantTarget.CellHalf N S))

/-- Hivert and Scott, arXiv:2609.01440v1, Conjecture 7.9. -/
def wishpool_target_prop : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (𝕂 : Type) [Field 𝕂]
    (X : Fin (N-1) → 𝕂) (Y : Fin (N-2) → 𝕂),
    OkadaDiscriminantTarget.identity N 𝕂
      (OkadaDiscriminantTarget.definingPairs N 𝕂 X Y)
