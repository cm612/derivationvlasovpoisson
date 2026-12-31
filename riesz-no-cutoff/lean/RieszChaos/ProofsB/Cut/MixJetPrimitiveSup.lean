module

public import RieszChaos.ProofsB.ShlM1Sup
public import RieszChaos.ProofsB.Cut.MixJetPairGeometry

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology RieszChaos
open scoped InnerProduct InnerProductSpace

set_option maxHeartbeats 500000 in
/-- Pointwise bound on the symmetrised shell kernel. -/
theorem cut_mix_shell_b_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} (hα : 0 < α)
    (hχ : SmoothCutoff χ) {B Ls C : ℝ}
    (hB0 : 0 ≤ B) (hLs0 : 0 ≤ Ls) (hC0 : 0 ≤ C)
    (hBd : ∀ t ∈ profileTimeInterval T, ∀ z, ‖velocityScore f t z‖ ≤ B)
    (hLsd : ∀ t ∈ profileTimeInterval T, ∀ z z', ‖velocityScore f t z-velocityScore f t z'‖ ≤ Ls*phaseDist z z')
    (hC : ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T, ∀ x, ‖shellRieszField α χ r f t x‖ ≤ C*r^(3-α)) :
    let K := Ls + 2 * B * C
    ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖shellSymmetrisedKernel α χ r f t z z'‖ ≤
        K * ((‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
            (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0)) +
          K * r ^ (3 - α) := by
  dsimp only
  intro r hr t ht z z'
  rw [shl_shell_symm_eq, Real.norm_eq_abs]
  set D := ‖position z - position z'‖ + ‖velocity z - velocity z'‖ with hD
  set ifK := (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0) with hifK
  have hD0 : 0 ≤ D := by positivity
  have hifK0 : 0 ≤ ifK := by
    rw [hifK]; split_ifs <;> positivity
  have hK' : ‖shellRieszKernel α χ r (position z - position z')‖ ≤ ifK :=
    shl_shell_kernel_le hα hχ hr (position z - position z')
  have hpd : phaseDist z z' ≤ D := shl_phaseDist_le z z'
  have hΔ : ‖velocityScore f t z - velocityScore f t z'‖ ≤ Ls * D :=
    (hLsd t ht z z').trans (mul_le_mul_of_nonneg_left hpd hLs0)
  set p : ℝ := r ^ (3 - α) with hp
  have hp0 : 0 ≤ p := by positivity
  have T1 : |⟪velocityScore f t z - velocityScore f t z',
      shellRieszKernel α χ r (position z - position z')⟫_ℝ| ≤ Ls * D * ifK := by
    calc _ ≤ ‖velocityScore f t z - velocityScore f t z'‖ *
          ‖shellRieszKernel α χ r (position z - position z')‖ := abs_real_inner_le_norm _ _
      _ ≤ (Ls * D) * ifK :=
          mul_le_mul hΔ hK' (norm_nonneg _) (mul_nonneg hLs0 hD0)
      _ = Ls * D * ifK := rfl
  have T2 : |⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ| ≤ B * (C * p) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBd t ht z) (hC r hr t ht _) (norm_nonneg _) hB0)
  have T3 : |⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ| ≤ B * (C * p) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBd t ht z') (hC r hr t ht _) (norm_nonneg _) hB0)
  have hsum : |⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ -
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ| ≤
      Ls * D * ifK + B * (C * p) + B * (C * p) := by
    have h1 := abs_sub (⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ -
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ)
        ⟪velocityScore f t z', shellRieszField α χ r f t (position z')⟫_ℝ
    have h2 := abs_sub (⟪velocityScore f t z - velocityScore f t z',
        shellRieszKernel α χ r (position z - position z')⟫_ℝ)
        ⟪velocityScore f t z, shellRieszField α χ r f t (position z)⟫_ℝ
    linarith
  have hKp1 : Ls * D * ifK ≤ (Ls + 2 * B * C) * (D * ifK) := by
    have : Ls * D * ifK = Ls * (D * ifK) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hB0 hC0]) (mul_nonneg hD0 hifK0)
  have hKp2 : B * (C * p) + B * (C * p) ≤ (Ls + 2 * B * C) * p := by
    have : (Ls + 2 * B * C) * p = Ls * p + 2 * B * C * p := by ring
    rw [this]
    have : 0 ≤ Ls * p := mul_nonneg hLs0 hp0
    nlinarith
  calc |_| ≤ Ls * D * ifK + B * (C * p) + B * (C * p) := hsum
    _ ≤ (Ls + 2 * B * C) * (D * ifK) + (Ls + 2 * B * C) * p := by linarith
    _ = _ := by rw [hp]

set_option maxHeartbeats 500000 in
theorem cut_mix_primitive_sup_of_pointwise {α T : ℝ} {χ : ℝ → ℝ} {d : ℝ} {f g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α) (hd : d < 1 / 2)
    (hframe : IsVlasovFrame α T g Φ) {Λ K : ℝ} (hΛ0 : 0 ≤ Λ) (hK0 : 0 ≤ K)
    (hlip : ∀ t ∈ profileTimeInterval T, ∀ x x' : Pos,
      ‖rieszField α g t x - rieszField α g t x'‖ ≤ Λ * ‖x - x'‖)
    (hKb : ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖shellSymmetrisedKernel α χ r f t z z'‖ ≤
        K * ((‖position z - position z'‖ + ‖velocity z - velocity z'‖) *
          (if ‖position z - position z'‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0)) +
          K * r ^ (3 - α)) :
    ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ min (1 / 4) (1 / (8 * (Λ + 1))) → s ∈ Icc 0 T →
      ∀ z z' : Phase, |shlP T h α χ r f Φ s z z'| ≤ (27 * K * 2 ^ α + K) * r ^ (-1 + d) := by
  have hα : 0 < α := by linarith
  intro r h s hr hrh hh0 hs z z'
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hhpos : 0 < h := lt_of_lt_of_le hr hrh
  have hh14 : h ≤ 1 / 4 := le_trans hh0 (min_le_left _ _)
  have hh8 : h ≤ 1 / (8 * (Λ + 1)) := le_trans hh0 (min_le_right _ _)
  have hΛ1' : (Λ + 1) * h ≤ 1 / 8 := by
    have hpos : 0 < 8 * (Λ + 1) := by positivity
    have := (le_div_iff₀ hpos).1 hh8
    nlinarith
  have hΛh : Λ * h ≤ 1 / 8 := by nlinarith
  have hΛ1 : (Λ + 1) * h ≤ 1 := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hr0 : 0 ≤ r := hr.le
  have hmc : ∀ u ∈ Icc (0 : ℝ) h, micClamp T (s + u) = s + u := by
    intro u hu
    unfold micClamp
    rw [min_eq_left (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
  have hmem : ∀ u ∈ Icc (0 : ℝ) h, s + u ∈ profileTimeInterval T :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- Path quantities
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ → Pos, ∀ u, Y u =
      position (Φ (s + u) s z) - position (Φ (s + u) s z') := ⟨_, fun u => rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → Pos, ∀ u, W u =
      velocity (Φ (s + u) s z) - velocity (Φ (s + u) s z') := ⟨_, fun u => rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → Pos, ∀ u, G u =
      rieszField α g (s + u) (position (Φ (s + u) s z)) -
        rieszField α g (s + u) (position (Φ (s + u) s z')) := ⟨_, fun u => rfl⟩
  -- Pointwise kernel bound along the path
  have hbpt : ∀ u ∈ Icc (0 : ℝ) h,
      ‖shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z)
          (Φ (micClamp T (s + u)) s z')‖ ≤
        K * ((‖Y u‖ + ‖W u‖) * (if ‖Y u‖ ≤ 2 * r then 2 ^ α * r ^ (-α) else 0)) +
          K * r ^ (3 - α) := by
    intro u hu
    rw [hmc u hu, hYdef, hWdef]
    exact hKb r hr (s + u) (hmem u hu) (Φ (s + u) s z) (Φ (s + u) s z')
  -- exponent facts
  have hexp1 : r ^ (1 - α) ≤ r ^ (-1 + d) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hexp2 : r ^ (3 - α) ≤ r ^ (1 - α) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have hκr : (2 : ℝ) ^ α * r ^ (-α) * r = 2 ^ α * r ^ (1 - α) := by
    rw [show (1 : ℝ) - α = -α + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    ring
  unfold shlP micTriKernel
  by_cases hV : ∃ u0 ∈ Icc (0 : ℝ) h, ‖Y u0‖ ≤ 2 * r
  · obtain ⟨u0, hu0, hY0⟩ := hV
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ‖W u0‖ := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by rw [hb]; exact norm_nonneg _
    obtain ⟨E1, E2⟩ := cut_mix_pair_geometry hframe hs hΛ0 hlip hhpos.le hh14 hΛh hΛ1 hr0 hYdef hWdef hGdef
      hu0 hY0
    obtain ⟨hA, hB⟩ := shl_visit_consequences hΛ0 hhpos.le hh1 hr0 hΛh hu0 hY0 E1 E2
    rw [← hb] at hA hB
    set κ : ℝ := (2 : ℝ) ^ α * r ^ (-α) with hκ
    have hκ0 : 0 ≤ κ := by positivity
    have hcon : ∀ u ∈ Ioc (0 : ℝ) h,
        |(1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
            (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| ≤
          (K * κ * (3 * r) + K * r ^ (3 - α)) +
            (2 * K * κ * b) * (Icc (u0 - 6 * r / b) (u0 + 6 * r / b)).indicator
              (fun _ => (1 : ℝ)) u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) h := ⟨hu.1.le, hu.2⟩
      have hdu0 : 0 ≤ u / h := div_nonneg hu.1.le hhpos.le
      have hdu1 : u / h ≤ 1 := by rw [div_le_one hhpos]; exact hu.2
      have hw : |1 - u / h| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hβ := hbpt u hu'
      have hab : |(1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
            (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| ≤
          ‖shellSymmetrisedKernel α χ r f (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z)
            (Φ (micClamp T (s + u)) s z')‖ := by
        rw [abs_mul, ← Real.norm_eq_abs (shellSymmetrisedKernel α χ r f (micClamp T (s + u))
            (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))]
        exact mul_le_of_le_one_left (norm_nonneg _) hw
      refine hab.trans (hβ.trans ?_)
      by_cases hvu : ‖Y u‖ ≤ 2 * r
      · rw [if_pos hvu]
        have hWu := hA u hu'
        have hsum : (‖Y u‖ + ‖W u‖) * κ ≤ 3 * r * κ + 2 * b * κ := by
          have : ‖Y u‖ + ‖W u‖ ≤ 3 * r + 2 * b := by linarith
          nlinarith
        by_cases hbz : b = 0
        · rw [hbz]
          have : K * ((‖Y u‖ + ‖W u‖) * κ) ≤ K * κ * (3 * r) := by
            have : (‖Y u‖ + ‖W u‖) * κ ≤ κ * (3 * r) := by
              have h3 : ‖Y u‖ + ‖W u‖ ≤ 3 * r := by linarith
              nlinarith
            nlinarith
          simp only [mul_zero, zero_mul, add_zero, Set.indicator, mem_Icc] at *
          nlinarith
        · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
          have hmemJ : u ∈ Icc (u0 - 6 * r / b) (u0 + 6 * r / b) := by
            have hBu := hB u hu' (by linarith [hvu])
            have hdist : |u - u0| ≤ 6 * r / b := by
              rw [le_div_iff₀ hbpos]; linarith
            rw [abs_le] at hdist
            exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
          rw [indicator_of_mem hmemJ]
          have : K * ((‖Y u‖ + ‖W u‖) * κ) ≤ K * (3 * r * κ + 2 * b * κ) :=
            mul_le_mul_of_nonneg_left hsum hK0
          nlinarith
      · rw [if_neg hvu, mul_zero, mul_zero, zero_add]
        have : 0 ≤ (2 * K * κ * b) * (Icc (u0 - 6 * r / b) (u0 + 6 * r / b)).indicator
            (fun _ => (1 : ℝ)) u := by
          apply mul_nonneg
          · have : 0 ≤ K * κ := mul_nonneg hK0 hκ0
            have : 0 ≤ 2 * K * κ * b := by
              have := mul_nonneg (mul_nonneg hK0 hκ0) hb0
              linarith
            exact this
          · apply indicator_nonneg; intro _ _; norm_num
        have : 0 ≤ K * κ * (3 * r) := by positivity
        linarith
    have hI := shl_visit_integral (fun u : ℝ => (1 - u / h) * shellSymmetrisedKernel α χ r f
        (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      hhpos.le hh1 hr0 (by positivity) (by positivity) hb0 hcon
    refine hI.trans ?_
    have hkey : K * κ * (3 * r) + K * r ^ (3 - α) + 2 * K * κ * b * (12 * r / b) ≤
        27 * K * 2 ^ α * r ^ (1 - α) + K * r ^ (3 - α) := by
      have h24 : 2 * K * κ * b * (12 * r / b) ≤ 24 * K * κ * r := by
        rcases eq_or_lt_of_le hb0 with hbz | hbpos
        · rw [← hbz]; simp; positivity
        · have : 2 * K * κ * b * (12 * r / b) = 24 * K * κ * r := by
            field_simp
            ring
          linarith
      have h27 : K * κ * (3 * r) + 24 * K * κ * r = 27 * K * (2 ^ α * r ^ (1 - α)) := by
        rw [← hκr, hκ]; ring
      nlinarith
    have hfin : 27 * K * (2 ^ α * r ^ (1 - α)) + K * r ^ (3 - α) ≤
        (27 * K * 2 ^ α + K) * r ^ (-1 + d) := by
      have h1 : 27 * K * (2 ^ α * r ^ (1 - α)) ≤ 27 * K * 2 ^ α * r ^ (-1 + d) := by
        have : 27 * K * (2 ^ α * r ^ (1 - α)) = (27 * K * 2 ^ α) * r ^ (1 - α) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
      have h2 : K * r ^ (3 - α) ≤ K * r ^ (-1 + d) :=
        mul_le_mul_of_nonneg_left (hexp2.trans hexp1) hK0
      nlinarith
    linarith
  · push_neg at hV
    have hcon : ∀ u ∈ Ioc (0 : ℝ) h,
        |(1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
            (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')| ≤
          K * r ^ (3 - α) + 0 * (Icc ((0 : ℝ) - 6 * r / 0) (0 + 6 * r / 0)).indicator (fun _ => (1 : ℝ)) u := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) h := ⟨hu.1.le, hu.2⟩
      have hdu0 : 0 ≤ u / h := div_nonneg hu.1.le hhpos.le
      have hdu1 : u / h ≤ 1 := by rw [div_le_one hhpos]; exact hu.2
      have hw : |1 - u / h| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have hβ := hbpt u hu'
      have hvu : ¬ ‖Y u‖ ≤ 2 * r := not_le.2 (hV u hu')
      simp only [if_neg hvu, mul_zero, zero_add] at hβ
      rw [zero_mul, add_zero]
      calc |(1 - u / h) * shellSymmetrisedKernel α χ r f (micClamp T (s + u))
            (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')|
          = |1 - u / h| * ‖shellSymmetrisedKernel α χ r f (micClamp T (s + u))
            (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')‖ := by
            rw [abs_mul, Real.norm_eq_abs]
        _ ≤ 1 * (K * r ^ (3 - α)) := by
            apply mul_le_mul hw hβ (norm_nonneg _) zero_le_one
        _ = K * r ^ (3 - α) := one_mul _
    have hI := shl_visit_integral (u0 := 0) (b := 0) (c1 := K * r ^ (3 - α)) (c2 := 0)
      (fun u : ℝ => (1 - u / h) * shellSymmetrisedKernel α χ r f
        (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z'))
      hhpos.le hh1 hr0 (by positivity) (le_refl 0) (le_refl 0) hcon
    refine hI.trans ?_
    have hfin : K * r ^ (3 - α) + 0 * (12 * r / 0) ≤ (27 * K * 2 ^ α + K) * r ^ (-1 + d) := by
      have h2 : K * r ^ (3 - α) ≤ K * r ^ (-1 + d) :=
        mul_le_mul_of_nonneg_left (hexp2.trans hexp1) hK0
      have h3 : 0 ≤ 27 * K * 2 ^ α * r ^ (-1 + d) := by positivity
      nlinarith
    linarith

end RieszChaos.ProofsB
