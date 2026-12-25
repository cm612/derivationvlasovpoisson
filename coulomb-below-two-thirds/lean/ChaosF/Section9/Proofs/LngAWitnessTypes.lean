module

public import ChaosF.Section9.Proofs.LngAWitnessSec
public import ChaosF.Section9.Proofs.LngAWitnessEdge
public import ChaosF.Section9.Proofs.LngAWitnessSupport
public import ChaosF.Section9.Proofs.LngAWitnessPack

/-! # Witness events for the long-interval source test -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Classical Set

def lngA_wgraph {N : ℕ} (D : Block N) (P : Pm) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun l l' => l ∉ D.O ∧ l' ∉ D.O ∧
    Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l'

def lngA_wpred {N : ℕ} (D : Block N) (P : Pm) (l : Fin N) : Prop :=
  ∃ l' ∉ D.O, l' ≠ l ∧
    ((Sec D l' ∧ Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l') ∨
      (¬ Sec D l' ∧ Meets D (P.Lv N * sc (xT + xDd) N) (P.Lv N * sc xVd N) l l') ∨
      (¬ Sec D l' ∧ Meets D (P.Lv N * sc (xT + xD) N) (P.Lv N * sc xVd N) l l' ∧
        ∃ l'' ∉ D.O, l'' ≠ l ∧ l'' ≠ l' ∧
          Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l' l''))

def lngA_wpairs (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K : ℝ)
    (S : Set Phase) : Set (Fin 2 → Phase) :=
  {y | y 0 ∈ S ∧ (y 0, y 1) ∈ lngA_wedge φ t₀ N K xDd}

def lngA_wtriples (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K : ℝ)
    (S : Set Phase) : Set (Fin 3 → Phase) :=
  {y | y 0 ∈ S ∧
    (((y 0, y 1) ∈ lngA_wedge φ t₀ N K xf ∧ (y 1, y 2) ∈ lngA_M φ N t₀) ∨
      ((y 0, y 1) ∈ lngA_wedge φ t₀ N K xD ∧ (y 1, y 2) ∈ lngA_wedge φ t₀ N K xf))}

def lngA_wquads (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (K : ℝ)
    (S : Set Phase) : Set (Fin 4 → Phase) :=
  {y | y 0 ∈ S ∧ (y 0, y 1) ∈ lngA_wedge φ t₀ N K xf ∧
    (y 1, y 2) ∈ lngA_B m N ∧ (y 2, y 3) ∈ lngA_M φ N t₀}

lemma lngA_wreach {N : ℕ} (D : Block N) (P : Pm) (hN : 1 ≤ N) {i j : Fin N}
    (hi : i ∉ D.O) (hj : j ∉ D.O) (x : ℝ) (hx : x ≤ xf)
    (he : Meets D (P.Lv N * sc (xT + x) N) (P.Lv N * sc xVd N) i j) :
    (lngA_wgraph D P).Reachable i j := by
  by_cases hij : i = j
  · subst j
    exact SimpleGraph.Reachable.rfl
  apply SimpleGraph.Adj.reachable
  refine ⟨hij, Or.inl ⟨hi, hj, ?_⟩⟩
  obtain ⟨u, hu, hpos, hvel⟩ := he
  refine ⟨u, hu, hpos.trans ?_, hvel⟩
  have hLv : 0 ≤ P.Lv N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_left (gt_sc_le _ _ N hN (add_le_add_right hx _)) hLv

end ChaosF.Proofs
