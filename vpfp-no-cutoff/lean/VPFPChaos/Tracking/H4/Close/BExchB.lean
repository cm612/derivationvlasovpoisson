module

public import VPFPChaos.Tracking.H4.Close.BExchA
public import VPFPChaos.Tracking.X3.Exchangeability

/-!
# Exchangeability of the H4 weighted marginals, lintegral form

A relabelling `σ` of the particles that preserves the labels `≥ k` and fixes the labels `< k`
leaves the weight `trkH4_weight` of level `k` invariant, and it leaves `(Z_1..k, Z_1..n)` in law
invariant after relabelling. Consequently, the single exchange `Z_i ↔ Z_j` (both `≥ k`) and the
pair exchange (`i₁, i₂ ≥ k` to labels `k, k+1`) hold for the lintegrals against the weight.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3 VPFPChaos.Tracking.H4
open scoped NNReal ENNReal

/-- The tau stopping time is invariant under a relabelling of the path on `[0,T]`. -/
theorem trkH4b_tau_perm (φ : Pos → ℝ) (m : ℝ) (N n : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    (hT : 0 ≤ T) (σ : Equiv.Perm (Fin n)) {Z Z' : ℝ → Config n}
    (hrel : ∀ r ∈ Icc (0 : ℝ) T, Z' r = trkX3_permConfig σ (Z r)) :
    trkH4_tau φ m N b M0 T E Z' = trkH4_tau φ m N b M0 T E Z := by
  calc trkH4_tau φ m N b M0 T E Z'
      = trkX1_tau φ m N b M0 T E Z' := rfl
    _ = trkX1_tau φ m N b M0 T E (fun s => trkX3_permConfig σ (Z s)) :=
        trkX3_tau_congr φ m N n b M0 T E hT (fun t ht => hrel t ht)
    _ = trkX1_tau φ m N b M0 T E Z := trkX3_tau_perm φ m N n b M0 T E σ Z
    _ = trkH4_tau φ m N b M0 T E Z := rfl

/-- Reindexing a sum over the indices `P` by a permutation preserving `P`. -/
theorem trkH4b_sum_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ j, P (σ j) ↔ P j) (g : Fin n → ℝ) :
    ∑ j, (if P j then g (σ j) else 0) = ∑ j, (if P j then g j else 0) := by
  calc ∑ j, (if P j then g (σ j) else 0) = ∑ j, (if P (σ j) then g (σ j) else 0) :=
        Finset.sum_congr rfl fun j _ => by simp only [hP]
    _ = ∑ j, (if P j then g j else 0) := Equiv.sum_comp σ (fun j => if P j then g j else 0)

/-- A transposition of two labels `≥ k` preserves the labels `≥ k`. -/
theorem trkH4b_swap_pres {n k : ℕ} {i j : Fin n} (hi : k ≤ (i : ℕ)) (hj : k ≤ (j : ℕ)) :
    ∀ l : Fin n, k ≤ (l : ℕ) ↔ k ≤ ((Equiv.swap i j l : Fin n) : ℕ) := by
  intro l
  by_cases h1 : l = i
  · rw [h1, Equiv.swap_apply_left]
    exact ⟨fun _ => hj, fun _ => hi⟩
  · by_cases h2 : l = j
    · rw [h2, Equiv.swap_apply_right]
      exact ⟨fun _ => hi, fun _ => hj⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The level-`k` weight is invariant under a relabelling preserving the labels `≥ k`. -/
theorem trkH4b_weight_perm (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n k : ℕ} (hk : k ≤ n) (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos)
    (mfun : ℝ → ℝ) {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T) (hT : 0 ≤ T) (σ : Equiv.Perm (Fin n))
    (hσk : ∀ j : Fin n, k ≤ (j : ℕ) ↔ k ≤ ((σ j : Fin n) : ℕ))
    {ω : Config n × Noise n}
    (hrel : ∀ r ∈ Icc (0 : ℝ) T, Z (trkX3_permSample σ ω) r = trkX3_permConfig σ (Z ω r)) :
    trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s (trkX3_permSample σ ω)
      = trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
  have hsr : ∀ r ∈ Icc (0 : ℝ) s, ∀ j : Fin n, Z (trkX3_permSample σ ω) r j = Z ω r (σ j) := by
    intro r hr j
    exact congrFun (hrel r ⟨hr.1, hr.2.trans hsT.2⟩) j
  have hD : ∀ r ∈ Icc (0 : ℝ) s, ∀ x : Pos,
      trkH4_D φ (trkH4_a N) N E (Z (trkX3_permSample σ ω)) r x
        = trkH4_D φ (trkH4_a N) N E (Z ω) r x := by
    intro r hr x
    have key : ∑ j : Fin n, trkH4_Ka φ (trkH4_a N) (x - (trkX3_permConfig σ (Z ω r) j).1)
        = ∑ j : Fin n, trkH4_Ka φ (trkH4_a N) (x - (Z ω r j).1) :=
      Equiv.sum_comp σ (fun j => trkH4_Ka φ (trkH4_a N) (x - (Z ω r j).1))
    unfold trkH4_D
    rw [hrel r ⟨hr.1, hr.2.trans hsT.2⟩, key]
  have hc : ∀ r ∈ Icc (0 : ℝ) s, ∀ j : Fin n,
      trkH4_c φ (trkH4_a N) N E (Z (trkX3_permSample σ ω)) r j
        = trkH4_c φ (trkH4_a N) N E (Z ω) r (σ j) := by
    intro r hr j
    unfold trkH4_c
    rw [hD r hr, hsr r hr j]
  have hint : ∀ r ∈ Icc (0 : ℝ) s,
      ∑ j : Fin n, inner ℝ (trkH4_c φ (trkH4_a N) N E (Z (trkX3_permSample σ ω)) r j)
          (Gfun r (Z (trkX3_permSample σ ω) r j))
        = ∑ j : Fin n, inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) r j) (Gfun r (Z ω r j)) := by
    intro r hr
    calc _ = ∑ j : Fin n, inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) r (σ j))
            (Gfun r (Z ω r (σ j))) :=
          Finset.sum_congr rfl fun j _ => by rw [hc r hr j, hsr r hr j]
      _ = _ := Equiv.sum_comp σ
          (fun j => inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) r j) (Gfun r (Z ω r j)))
  have hI : ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
        inner ℝ (trkH4_c φ (trkH4_a N) N E (Z (trkX3_permSample σ ω)) r j)
          (Gfun r (Z (trkX3_permSample σ ω) r j))
      = ∫ r in (0 : ℝ)..s, ∑ j : Fin n,
        inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) r j) (Gfun r (Z ω r j)) :=
    intervalIntegral.integral_congr fun r hr => hint r (by rwa [Set.uIcc_of_le hs.1] at hr)
  have hsum : ∑ j : Fin n,
        (if k ≤ (j : ℕ) then u s (Z (trkX3_permSample σ ω) s j) - mfun t else 0)
      = ∑ j : Fin n, (if k ≤ (j : ℕ) then u s (Z ω s j) - mfun t else 0) := by
    simp only [hsr s ⟨hs.1, le_rfl⟩]
    exact trkH4b_sum_perm σ (fun j : Fin n => k ≤ (j : ℕ)) (fun j => (hσk j).symm)
      (fun j => u s (Z ω s j) - mfun t)
  have htau := trkH4b_tau_perm φ m N n b M0 T E hT σ (Z := Z ω)
    (Z' := Z (trkX3_permSample σ ω)) (fun r hr => hrel r hr)
  unfold trkH4_weight trkH4_chi
  rw [htau, hsum, hI]

end VPFPChaos.Tracking.H4.Close
