module

public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes

/-! Control a continued terminal block using only the stopped comparison
on nonnegative times, and only the reference acceleration after selecting
a representative relative velocity. -/

@[expose] public section

namespace CoulombCutoff

open Set

/-- For a nonnegative observation time the continuation needs only the
comparison on the actual stopped interval, not for all negative times. -/
theorem shortAvgExtended_close_stopped {N : ℕ} {ω : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (hω : ω = 1 ∨ ω = -1) {ts : ℝ} (hts : 0 ≤ ts) (Z₀ : Config N) (i : Fin N)
    {s C δ : ℝ} (hs : 0 ≤ s) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hclose : ∀ t ∈ Icc (0 : ℝ) ts, ‖Φ t Z₀ i - φ t 0 (Z₀ i)‖ ≤ δ)
    (hLip : ∀ z z', ‖φ s ts z - φ s ts z'‖ ≤ C * ‖z-z'‖) :
    ‖shortAvgExtended Φ φ ts Z₀ s i - φ s 0 (Z₀ i)‖ ≤ C * δ := by
  by_cases hst : s ≤ ts
  · rw [shortAvgExtended, if_pos hst]
    exact (hclose s ⟨hs,hst⟩).trans (le_mul_of_one_le_left hδ hC)
  · rw [shortAvgExtended, if_neg hst, ← IsVlasovCharacteristic.comp hω hf hφ s ts 0 (Z₀ i)]
    exact (hLip _ _).trans (mul_le_mul_of_nonneg_left (hclose ts ⟨hts,le_rfl⟩)
      (zero_le_one.trans hC))

/-- The paired continued position has the expected derivative on the entire
block. Its velocity remains in a half-speed tube around a representative
velocity, even if the block straddles the likelihood stop. -/
theorem shortAvgExtended_pair_representative {N : ℕ} {K : Pos → Pos} {ω : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hΦ : IsParticleFlow K Φ)
    (hφ : IsVlasovCharacteristic ω f φ) (hω : ω = 1 ∨ ω = -1)
    {ts a b C δ A ε t₁ : ℝ} (hts : 0 ≤ ts) (ha : 0 ≤ a) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (Z₀ : Config N) (i j : Fin N)
    (hclose : ∀ t ∈ Icc (0 : ℝ) ts, ∀ k,
      ‖Φ t Z₀ k - φ t 0 (Z₀ k)‖ ≤ δ)
    (hLip : ∀ s ∈ Icc a b, ∀ z z', ‖φ s ts z - φ s ts z'‖ ≤ C * ‖z-z'‖)
    (hfield : ∀ s ∈ Icc a b, ∀ x, ‖selfField ω f s x‖ ≤ A)
    (ht₁ : t₁ ∈ Icc a b) (u : Pos)
    (hu : ‖(shortAvgExtended Φ φ ts Z₀ t₁ i).2 -
        (shortAvgExtended Φ φ ts Z₀ t₁ j).2 - u‖ ≤ ε)
    (hsmall : 4*(C*δ)+2*A*(b-a)+2*ε ≤ ‖u‖/2) :
    let X := fun s => (shortAvgExtended Φ φ ts Z₀ s i).1 -
      (shortAvgExtended Φ φ ts Z₀ s j).1
    let V := fun s => (shortAvgExtended Φ φ ts Z₀ s i).2 -
      (shortAvgExtended Φ φ ts Z₀ s j).2
    (∀ s, HasDerivAt X (V s) s) ∧
    (∀ s ∈ Icc a b, ‖V s-u‖ ≤ ‖u‖/2) ∧
    (∀ s ∈ Icc a b, ∀ w : Pos, ‖w-V s‖ ≤ ε → ‖w‖ ≤ 2*‖u‖) := by
  intro X V
  let Vref := fun s => (φ s 0 (Z₀ i)).2 - (φ s 0 (Z₀ j)).2
  let acc := fun s => selfField ω f s (φ s 0 (Z₀ i)).1 - selfField ω f s (φ s 0 (Z₀ j)).1
  have hdiff (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt Vref (acc s) (Icc a b) s := by
    have hv (k : Fin N) : HasDerivAt (fun t => (φ t 0 (Z₀ k)).2)
        (selfField ω f s (φ s 0 (Z₀ k)).1) s := by
      simpa [Function.comp_def] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := φ s 0 (Z₀ k))).comp_hasDerivAt s (hφ.deriv 0 (Z₀ k) s)
    exact ((hv i).sub (hv j)).hasDerivWithinAt
  have hacc (s : ℝ) (hs : s ∈ Icc a b) : ‖acc s‖ ≤ 2*A := by
    unfold acc
    have hi := hfield s hs (φ s 0 (Z₀ i)).1
    have hj := hfield s hs (φ s 0 (Z₀ j)).1
    exact (norm_sub_le _ _).trans (by linarith)
  have hv (s : ℝ) (hs : s ∈ Icc a b) : ‖V s-Vref s‖ ≤ 2*(C*δ) := by
    have hvel (k : Fin N) : ‖(shortAvgExtended Φ φ ts Z₀ s k).2 - (φ s 0 (Z₀ k)).2‖ ≤ C*δ :=
      (norm_snd_le _).trans (shortAvgExtended_close_stopped hf hφ hω hts Z₀ k
        (ha.trans hs.1) hC hδ (fun t ht => hclose t ht k) (hLip s hs))
    have heq : V s - Vref s =
        ((shortAvgExtended Φ φ ts Z₀ s i).2 - (φ s 0 (Z₀ i)).2) -
        ((shortAvgExtended Φ φ ts Z₀ s j).2 - (φ s 0 (Z₀ j)).2) := by dsimp [V, Vref]; abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hvel i,hvel j])
  refine ⟨fun s => (shortAvgExtended_position_hasDerivAt hΦ hφ ts Z₀ i s).sub
    (shortAvgExtended_position_hasDerivAt hΦ hφ ts Z₀ j s), ?_⟩
  exact shortAvg_representative_speed hdiff (by positivity : 0 ≤ 2*A) hacc hv ht₁ u hu
    (by linarith)


set_option maxHeartbeats 1000000 in
/-- An encounter of the two characteristics launched from the shifted marks
implies an encounter of the continued actual trajectories. The two launch
positions agree, so the error gains the elapsed time even across the stop. -/
theorem shortAvgExtended_pair_anchored_visit {N : ℕ} {K : Pos → Pos} {ω : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → Config N → Config N} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hΦ : IsParticleFlow K Φ)
    (hφ : IsVlasovCharacteristic ω f φ) (hω : ω = 1 ∨ ω = -1)
    {ts a s C δ ρ : ℝ} (hts : 0 ≤ ts) (ha : 0 ≤ a) (has : a ≤ s)
    (hC : 1 ≤ C) (hδ : 0 ≤ δ) (Z₀ : Config N) (i j : Fin N)
    (hclose : ∀ t ∈ Icc (0 : ℝ) ts, ∀ k, ‖Φ t Z₀ k - φ t 0 (Z₀ k)‖ ≤ δ)
    (hLip : ∀ t ∈ Icc a s, ∀ t' ∈ ({a,ts} : Set ℝ), ∀ z z',
      ‖φ t t' z - φ t t' z'‖ ≤ C * ‖z-z'‖)
    {z z' : Phase}
    (hz : z.1 = (shortAvgExtended Φ φ ts Z₀ a i).1)
    (hz' : z'.1 = (shortAvgExtended Φ φ ts Z₀ a j).1)
    (hzi : ‖z - shortAvgExtended Φ φ ts Z₀ a i‖ ≤ C*δ)
    (hzj : ‖z' - shortAvgExtended Φ φ ts Z₀ a j‖ ≤ C*δ)
    (hvisit : ‖(φ s a z).1 - (φ s a z').1‖ ≤ ρ) :
    ‖(shortAvgExtended Φ φ ts Z₀ s i).1 - (shortAvgExtended Φ φ ts Z₀ s j).1‖ ≤
      ρ+2*((1+2*C)*(C*δ))*(s-a) := by
  have hci (k : Fin N) (t : ℝ) (ht : t ∈ Icc a s) :
      ‖shortAvgExtended Φ φ ts Z₀ t k - φ t 0 (Z₀ k)‖ ≤ C*δ :=
    shortAvgExtended_close_stopped hf hφ hω hts Z₀ k (ha.trans ht.1) hC hδ
      (fun v hv => hclose v hv k) (hLip t ht ts (by simp))
  exact shortAvg_pair_visit_from_anchored hf hφ hω
    (X := fun t => shortAvgExtended Φ φ ts Z₀ t i)
    (Y := fun t => shortAvgExtended Φ φ ts Z₀ t j)
    (a := a) (b := s) (δ := C*δ) (zref := Z₀ i) (zref' := Z₀ j) (zero_le_one.trans hC)
    (fun t _ => (shortAvgExtended_position_hasDerivAt hΦ hφ ts Z₀ i t).hasDerivWithinAt)
    (fun t _ => (shortAvgExtended_position_hasDerivAt hΦ hφ ts Z₀ j t).hasDerivWithinAt)
    (fun t ht => hLip t ht a (by simp)) (hci i) (hci j) hz hz' hzi hzj
    ⟨has,le_rfl⟩ hvisit

end CoulombCutoff
