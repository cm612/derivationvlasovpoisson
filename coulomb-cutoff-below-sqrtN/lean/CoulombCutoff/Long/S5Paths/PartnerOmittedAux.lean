module

public import CoulombCutoff.Long.S5Paths.ThirdParticle
public import CoulombCutoff.Long.S5Paths.PartnerSpeedAux

@[expose] public section

namespace CoulombCutoff

/-- All path speeds are above `L⁻⁵`, including the lowest global test. -/
theorem partner_path_speed_floor {β : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    lScale N ^ (-(5 : ℝ)) ≤ U := by
  have hL := one_lt_lScale hN
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  have hmult (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : x ≤ x * 2 ^ m :=
    le_mul_of_one_le_right hx (one_le_pow₀ (by norm_num))
  rcases hs with ⟨_, _, _, ⟨m, hm⟩, _⟩ | ⟨⟨m, hm⟩, _, _, _, _, _, _⟩
  · rw [hm]
    exact (Real.rpow_le_rpow_of_exponent_le hL.le (by
      rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange])).trans
        (hmult _ (by positivity) _)
  · rw [hm, PathRange.Rsc]
    exact (Real.rpow_le_rpow_of_exponent_le hL.le (by
      rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange])).trans
        (hmult _ (by positivity) _)

/-- The omitted-label threshold and the stopped trajectory error are both `o(U)` uniformly
on the entire family of path windows. -/
theorem partner_omitted_margins {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (D : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ T Δ U H a LJ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ →
        D * etaScale β N ≤ U ∧ D * lScale N ^ (-(6.35 : ℝ)) ≤ U := by
  obtain ⟨N₀, hN₀⟩ := lScale_rpow_eventually (e := 1) (by norm_num) (max D 0)
  refine ⟨max N₀ 2, fun N hN T Δ U H a LJ hs => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hL := one_lt_lScale hN2
  obtain ⟨_, hη, _, _⟩ := partner_speed_scale_bounds hβ hN2 hs
  have hp := partner_path_speed_floor hN2 hs
  have hD : max D 0 ≤ lScale N := by
    simpa only [Real.rpow_one] using hN₀ N (by omega)
  have hc (x : ℝ) (hx : 0 ≤ x) (hupper : x ≤ lScale N ^ (-(6 : ℝ))) : D * x ≤ U :=
    calc D * x ≤ max D 0 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx
         _ ≤ lScale N * lScale N ^ (-(6 : ℝ)) := mul_le_mul hD hupper hx (by linarith)
         _ = lScale N ^ (1 : ℝ) * lScale N ^ (-(6 : ℝ)) := by rw [Real.rpow_one]
         _ = lScale N ^ (-(5 : ℝ)) := by
           rw [← Real.rpow_add (by linarith), show (1 : ℝ) + -6 = -5 by norm_num]
         _ ≤ _ := hp
  exact ⟨hc _ (by unfold etaScale cutoffScale; positivity)
    (hη.trans (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num))),
    hc _ (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num))⟩

/-- An omitted label close to the centre is far from the partner at the start. Inverse
stability converts this phase-space separation into speed at a near-force contact. -/
theorem partner_omitted_contact_speed {φ : ℝ → ℝ → Phase → Phase}
    {T Lip : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 < Lip)
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z) (hself : ∀ t z, φ t t z = z)
    {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {zi zj zk Zj Zk : Phase} {e b U Cc : ℝ} (hCc : 0 < Cc)
    (hj : phaseDist Zj (φ t a zj) ≤ e) (hk : phaseDist Zk (φ t a zk) ≤ e)
    (hnear : phaseDist zi zk ≤ U / (2 * Cc)) (hsep : U / Cc ≤ phaseDist zi zj)
    (hcontact : ‖Zj.1 - Zk.1‖ ≤ b)
    (hsmall : 2 * Lip * (2 * e + b) ≤ U / (4 * Cc)) :
    U / (8 * Cc * Lip) ≤ ‖Zj.2 - Zk.2‖ := by
  have hmarks := multAux_dist_triangle zi zk zj
  rw [multAux_dist_comm zk zj] at hmarks
  have hd : U / (2 * Cc) ≤ phaseDist zj zk := by
    rw [show U / Cc = 2 * (U / (2 * Cc)) by field_simp] at hsep
    linarith
  have hi := (multAux_encounter_dist hLip hLip0.le hcomp hself ha ht hj hk).2
  have hp : phaseDist Zj Zk ≤ b + ‖Zj.2 - Zk.2‖ := by
    unfold phaseDist
    exact add_le_add_left hcontact _
  have hx := mul_le_mul_of_nonneg_left (add_le_add_left hp (2 * e)) (by positivity : 0 ≤ 2 * Lip)
  have hl : U / (4 * Cc) ≤ 2 * Lip * ‖Zj.2 - Zk.2‖ := by
    have hh : U / (2 * Cc) = 2 * (U / (4 * Cc)) := by field_simp <;> ring
    linarith only [hd, hi, hx, hsmall, hh]
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 4 * Cc)
  have hU : U / (4 * Cc) * (4 * Cc) = U := by field_simp
  rw [hU] at he
  nlinarith only [he]

/-- Omission in the extended range discards at most the near labels and the centre. -/
theorem partner_omitted_card {N : ℕ} (pd : PathData N) (Z₀ : Config N) (a : ℝ)
    (i j : Fin N) (Cn : ℝ) (hext : 67 / 120 < pd.β)
    (hnear : (((Finset.univ.erase i).filter (fun k =>
      phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ)
        ≤ Cn * lScale N ^ (3.9 : ℝ))
    (hL : 1 ≤ lScale N) :
    (((Finset.univ.erase j) \ pd.countedThird Z₀ a i).card : ℝ) ≤
      (max Cn 0 + 1) * lScale N ^ (3.9 : ℝ) := by
  classical
  let A := (Finset.univ.erase i).filter (fun k =>
    phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))
  have hsub : (Finset.univ.erase j) \ pd.countedThird Z₀ a i ⊆ insert i A := by
    intro k hk
    by_cases hki : k = i
    · simp [hki]
    · apply Finset.mem_insert_of_mem
      have hom := (Finset.mem_sdiff.mp hk).2
      have hclose : phaseDist (pd.Φ a Z₀ i) (pd.Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)) := by
        apply lt_of_not_ge
        intro h
        exact hom (by simp [PathData.countedThird, hext.not_ge, h])
      exact Finset.mem_filter.mpr ⟨by simp [hki], hclose⟩
  have hc : (((Finset.univ.erase j) \ pd.countedThird Z₀ a i).card : ℝ) ≤ (A.card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hsub |>.trans (Finset.card_insert_le _ _))
  have hP : 1 ≤ lScale N ^ (3.9 : ℝ) := Real.one_le_rpow hL (by norm_num)
  calc
    _ ≤ _ := hc
    _ ≤ Cn * lScale N ^ (3.9 : ℝ) + 1 := add_le_add hnear le_rfl
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hP

end CoulombCutoff
