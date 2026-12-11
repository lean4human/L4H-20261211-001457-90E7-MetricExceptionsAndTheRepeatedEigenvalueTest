import Mathlib

-- note.tex, Sections 1 and 4. Two terminals and the interior vertices of three paths.
abbrev ThetaVertex (lengths : Fin 3 → ℕ) :=
  Fin 2 ⊕ (Σ i : Fin 3, Fin (lengths i - 1))

-- note.tex, Section 4. Adjacency consists precisely of the edges along the three paths.
def thetaGraph (lengths : Fin 3 → ℕ) : SimpleGraph (ThetaVertex lengths) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val

-- note.tex, Section 4. The three path lengths in order.
abbrev thetaLengths (a b c : ℕ) : Fin 3 → ℕ :=
  ![a, b, c]

-- note.tex, Sections 1 and 3. M_e = D - e A.
noncomputable def spectralMatrix {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ - e • G.adjMatrix ℝ

-- note.tex, Section 3. Algebraic eigenvalue multiplicity for the real symmetric matrices.
noncomputable def eigenMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e eigenvalue : ℝ) : ℕ := by
  classical
  exact (spectralMatrix G e).charpoly.rootMultiplicity eigenvalue

-- note.tex, Section 1. The largest eigenvalue multiplicity.
noncomputable def maxMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : ℕ :=
  sSup (Set.range (eigenMultiplicity G e))

-- note.tex, Section 1. The minimum size of a set of vertices that distinguishes distance profiles.
noncomputable def metricDimension {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    ∀ u v : V, u ≠ v → ∃ w ∈ S, G.dist u w ≠ G.dist v w}

def wishpool_target_prop : Prop :=
  (∀ m : ℕ, 2 ≤ m →
    let equal := thetaGraph (thetaLengths m m m)
    let shifted := thetaGraph (thetaLengths m m (m + 2))
    (∀ e : ℝ, (e = 1 ∨ e = -1) →
      maxMultiplicity equal e ≠ metricDimension equal ∧
      maxMultiplicity shifted e ≠ metricDimension shifted ∧
      maxMultiplicity equal e = 2)) ∧
  (∀ a b c : ℕ, 1 ≤ a → a ≤ b → b ≤ c → 2 ≤ b →
    ¬ (a = b ∧ (c = a ∨ c = a + 2)) →
    let G := thetaGraph (thetaLengths a b c)
    ∀ e : ℝ, (e = 1 ∨ e = -1) →
      (maxMultiplicity G e = metricDimension G ↔
        ∃ eigenvalue : ℝ, 2 ≤ eigenMultiplicity G e eigenvalue))
