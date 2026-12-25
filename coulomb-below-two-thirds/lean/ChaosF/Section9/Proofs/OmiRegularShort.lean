module

public import ChaosF.Section3.Proofs.RegPiece
public import ChaosF.Section3.Proofs.RegCrossInt
public import ChaosF.Section9.Proofs.OmiRegularWiden
public import ChaosF.Section9.Proofs.OmiRegularRestart

/-! # Short-window partner counts using translated additional-medium tubes -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set Classical

theorem omi_regular_short (T pad Cf cf : ℝ) (m₀ : ℕ) (CR : ℝ) (hCR : 0 < CR)
    (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, i ∉ D.O →
      t ≤ H.entry D i → ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm N → U ≤ (N : ℝ) ^ 5 →
      ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ t → s' - s ≤ sc ehs N / U →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc s s', j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤ C * logScale N := by
  obtain ⟨Cw, hCw, N_W, hW⟩ := omi_regular_widen T pad Cf cf K CR hK hCR
  refine ⟨4 * CR + Cw, by linarith, ?_⟩
  obtain ⟨N_R, hR⟩ := omi_regular_restart T pad Cf cf
  obtain ⟨N_A, hA⟩ := rp_absorb
  obtain ⟨N_P, hP⟩ := rg_pair_gen_small (le_max_right Cf 0)
  obtain ⟨N_E, hEE⟩ := rr_eHat_le (T := T) (pad := pad)
  obtain ⟨N_L, hL⟩ := omi_regular_speed_limit
  refine ⟨N_R+N_A+N_P+N_E+N_L+N_W+2, ?_⟩
  intro f hf N hN D hD hpad hm RT H hH t hyp ht i hiO hti l U hUd hU5 s s' hs0 hss' hs't hdur
  have hN2 : 2 ≤ N := by omega
  subst hm
  subst hUd
  set U := 2 ^ l * sc eUm N with hU_def
  have hN1 : 1 ≤ N := by omega
  have hsm := hP N (by omega)
  have hab := hA N (by omega)
  have ht0 : 0 ≤ t := (hs0.trans hss').trans hs't
  have hsH : 0 ≤ sc eH N := (rs_sc_pos _ N hN1).le
  have hsH3 : s' ≤ 3 * sc eH N := by linarith [hD.range.2]
  have hE_e : H.eHat D t i ≤ sc eds N := hEE f N (by omega) D H hD hpad hH ⟨ht0, ht⟩ i hti
  have hê0 : 0 < H.eHat D t i := rh_eHat_pos D hD H hH hN1 ht0 i
  have hUpos : 0 < U := mul_pos (by positivity) (rs_sc_pos _ N hN1)
  by_cases hU₂ : 2 * U ≤ (N : ℝ) ^ 5
  swap
  · have hempty : (Finset.univ.filter (fun j : Fin N =>
        (∃ u ∈ Icc s s', j ∈ H.partners D u i) ∧
        U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      obtain ⟨_, ⟨u, hu, hpj⟩, hjlo, hjhi⟩ := Finset.mem_filter.mp hj
      have hw := rx_w_le D H RT hiO hpj
      exact hU₂ (by linarith only [hjlo, hw, hL N (by omega) hN2])
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by linarith) (zero_le_one.trans (ro_logScale_ge hN2))

  have hUe : sc eUm N ≤ U := le_mul_of_one_le_left (rs_sc_pos _ N hN1).le (one_le_pow₀ (by norm_num))
  have hsU : sc eds N ≤ U := le_trans (rg_sc_le (by unfold eds eUm eU lStar eP eta; norm_num) N hN1) hUe
  have hêU : H.eHat D t i ≤ U := hE_e.trans hsU
  have hII : (s' - s) * U ≤ sc ehs N := (le_div_iff₀ hUpos).mp hdur
  have hdur_s : s' - s ≤ sc eh0 N / U :=
    (le_div_iff₀ hUpos).mpr (hII.trans (rg_sc_le (by unfold ehs eh0 eta; norm_num) N hN1))
  obtain ⟨z, -, hzN, hzb⟩ := hR f hf N (by omega) D hD hpad H hH t hyp ht i hiO (RT.speed i hiO).2 hti s ⟨hs0, hss'.trans hs't⟩
  have hU5' : (2 : ℝ) ^ l * sc eUm N ≤ (N : ℝ) ^ 5 := hU5
  have hs3 : s ∈ Icc 0 (3 * sc eH N) := ⟨hs0, hss'.trans hsH3⟩
  have hs3' : s' ∈ Icc s (3 * sc eH N) := ⟨hss', hsH3⟩
  -- the five tubes
  obtain ⟨Tk, hTk⟩ : ∃ Tk : Cls → Finset (Fin N), ∀ κ, Tk κ = tubeCount D.φ D.t₀ (D.γ 0)
      (live D.O fun j => cls D.φ D.t₀ (D.γ 0) D.m₀ D.O j = κ ∧ ¬ AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j)
      (Icc s s') (10000 * tubeWidth N (sc (ebHat κ) N) U) U z := ⟨_, fun κ => rfl⟩
  obtain ⟨Tadd, hTadd⟩ : ∃ Ta : Finset (Fin N), Ta = tubeCount D.φ D.t₀ (D.γ 0)
      (live D.O fun j => AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j) (Icc s s') (10 * max (sc (eB lStar) N) (sc eb N / U)) U z :=
    ⟨_, rfl⟩
  obtain ⟨Tsh, hTsh⟩ : ∃ Ts : Finset (Fin N), Ts = tubeCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) (Icc s s')
      (10000 * (sc (ehs + eds) N / min 1 U)) U z := ⟨_, rfl⟩
  have hTk_card : ∀ κ, (Tk κ).card ≤ CR * logScale N := fun κ => by
    rw [hTk]
    exact RT.tracks κ eUm (by simp) l hU5' s hs3 s' hs3' hdur_s z (by linarith only [hzN])
  have hTadd_card : (Tadd).card ≤ Cw * logScale N := by
    rw [hTadd]
    exact hW f hf N (by omega) D hD hpad RT l U rfl hU₂ s s' hs0 hss' (hs't.trans ht) hdur z hzN
  have hsh_card : (s' - s) * U ≤ sc ehs N → (Tsh).card ≤ CR * logScale N := fun h => by
    rw [hTsh]
    exact RT.tracks_short l hU5' s hs3 s' hs3' ((le_div_iff₀ hUpos).2 h) z (by linarith only [hzN])
  have hL0 : 0 ≤ logScale N := by linarith [ro_logScale_ge hN2]
  have hsc0 : ∀ a, 0 ≤ sc a N := fun a => (rs_sc_pos a N hN1).le
  -- the common partner data: for `j` in the filter, a time `u` and the two estimates
  have hpart : ∀ j : Fin N, (∃ u ∈ Icc s s', j ∈ H.partners D u i) → U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ →
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U → ∃ u ∈ Icc s s', j ∈ H.partners D u i ∧
        ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 3 * (H.eHat D t i * (s' - s)) + sc eb N + sc (ebHat (D.kind j)) N ∧
        ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U := by
    rintro j ⟨u, hu, hj⟩ - hhi
    have huI : u ∈ Icc s t := ⟨hu.1, hu.2.trans hs't⟩
    obtain ⟨hp, hv⟩ := rp_meet hf hN2 hsm hab D hD hpad H hH hyp ht hti ⟨hs0, hss'.trans hs't⟩ z hzb hUe hsU hêU huI hj hhi
    refine ⟨u, hu, hj, ?_, hv⟩
    have hm3 : 3 * H.eHat D t i * (u - s) ≤ 3 * (H.eHat D t i * (s' - s)) := by
      have h := mul_le_mul_of_nonneg_left (show u - s ≤ s' - s by linarith [hu.2]) hê0.le
      nlinarith
    linarith
  have memK : ∀ (κ : Cls) (j : Fin N) (u : ℝ), u ∈ Icc s s' → j ∉ D.O → D.kind j = κ →
      ¬ AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j →
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * tubeWidth N (sc (ebHat κ) N) U →
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U → j ∈ Tk κ := by
    intro κ j u hu hjO hκ hna hw hv
    rw [hTk]; unfold tubeCount; rw [Finset.mem_filter]
    refine ⟨?_, u, hu, hw, hv⟩
    exact rp_mem_live _ _ j hjO ⟨hκ, hna⟩
  have memAdd : ∀ (j : Fin N) (u : ℝ), u ∈ Icc s s' → j ∉ D.O → AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j →
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10 * max (sc (eB lStar) N) (sc eb N / U) →
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U → j ∈ Tadd := by
    intro j u hu hjO hadd hw hv
    rw [hTadd]; unfold tubeCount; rw [Finset.mem_filter]
    exact ⟨rp_mem_live _ _ j hjO hadd, u, hu, hw, hv⟩
  have memSh : ∀ (j : Fin N) (u : ℝ), u ∈ Icc s s' → j ∉ D.O →
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * (sc (ehs + eds) N / min 1 U) →
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U → j ∈ Tsh := by
    intro j u hu hjO hw hv
    rw [hTsh]; unfold tubeCount; rw [Finset.mem_filter]
    refine ⟨?_, u, hu, hw, hv⟩
    exact rp_mem_live _ _ j hjO trivial
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin N), J = Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc s s', j ∈ H.partners D u i) ∧
      U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U) := ⟨_, rfl⟩
  rw [← hJ]
  have hkind : ∀ (κ : Cls) (j : Fin N), j ∈ Tk κ → j ∈ Tk Cls.primary ∪ Tk Cls.medium ∪ Tk Cls.secondary := by
    intro κ j h
    cases κ <;> first
      | exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      | exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      | exact Finset.mem_union_right _ h
  have hm0 : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hUpos _) one_pos
  have hm1 : min (U ^ (3 / 2 : ℝ)) 1 ≤ 1 := min_le_right _ _
  have hdsU : 0 ≤ s' - s := by linarith
  have hCL : 0 ≤ CR * logScale N := mul_nonneg hCR.le hL0
  have hjO' : ∀ (j : Fin N) (u : ℝ), j ∈ H.partners D u i → j ∉ D.O := fun j u hj h =>
    (Finset.mem_filter.1 hj).2.1 (Finset.mem_union_left _ h)
  have hW0 : 0 ≤ sc (ehs + eds) N / min 1 U := div_nonneg (hsc0 _) (le_min zero_le_one hUpos.le)
  have hpj : ∀ j ∈ J, ∃ u ∈ Icc s s', j ∈ H.partners D u i ∧
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 3 * (H.eHat D t i * (s' - s)) + sc eb N + sc (ebHat (D.kind j)) N ∧
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U := by
    intro j hjJ
    rw [hJ] at hjJ
    obtain ⟨hex, hlo, hhi⟩ := (Finset.mem_filter.1 hjJ).2
    exact hpart j hex hlo hhi
  have hA0 : 0 ≤ H.eHat D t i * (s' - s) := mul_nonneg hê0.le hdsU
  have hsd : s' - s ≤ sc ehs N / U := (le_div_iff₀ hUpos).2 hII
  have hAW : H.eHat D t i * (s' - s) ≤ sc (ehs + eds) N / min 1 U := by
    have h1 : H.eHat D t i * (s' - s) ≤ sc eds N * (sc ehs N / U) :=
      mul_le_mul hE_e hsd hdsU (hsc0 _)
    have h2 : sc eds N * (sc ehs N / U) = sc (ehs + eds) N / U := by
      rw [← mul_div_assoc, rs_sc_mul _ _ _ hN1, add_comm]
    have h3 : sc (ehs + eds) N / U ≤ sc (ehs + eds) N / min 1 U :=
      div_le_div_of_nonneg_left (hsc0 _) (lt_min one_pos hUpos) (min_le_right _ _)
    linarith
  have hcovII : J ⊆ Tk Cls.primary ∪ Tk Cls.medium ∪ Tk Cls.secondary ∪ Tadd ∪ Tsh := by
    refine Finset.subset_iff.2 fun j hjJ => ?_
    obtain ⟨u, hu, hj, hp, hv⟩ := hpj j hjJ
    have hjO := hjO' j u hj
    have hbb := rp_ebHat_bounds N hN1 (D.kind j)
    obtain ⟨hq0, hbq, -⟩ := rp_qfacts hUpos (hsc0 (ebHat (D.kind j)))
    by_cases hadd : AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j
    · have hk := rp_add_kind D j hadd
      have hbm : sc (ebHat (D.kind j)) N = sc (eB lStar) N := by rw [hk]; rfl
      rw [hbm] at hp hbb
      have hM0 : 0 ≤ max (sc (eB lStar) N) (sc eb N / U) := le_max_of_le_left (hsc0 _)
      have hbM : sc eb N ≤ max (sc (eB lStar) N) (sc eb N / U) := hbb.1.trans (le_max_left _ _)
      have hBM : sc (eB lStar) N ≤ max (sc (eB lStar) N) (sc eb N / U) := le_max_left _ _
      by_cases hWM : sc (ehs + eds) N / min 1 U ≤ max (sc (eB lStar) N) (sc eb N / U)
      · have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10 * max (sc (eB lStar) N) (sc eb N / U) := by
          linarith
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (memAdd j u hu hjO hadd hw hv))
      · have hWM' := not_le.1 hWM
        have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * (sc (ehs + eds) N / min 1 U) := by
          linarith
        exact Finset.mem_union_right _ (memSh j u hu hjO hw hv)
    · have hbU := hbb.1
      by_cases hWq : sc (ehs + eds) N / min 1 U ≤ min (sc eh0 N) (sc (ebHat (D.kind j)) N / min (U ^ (3 / 2 : ℝ)) 1)
      · have hWh : sc (ehs + eds) N / min 1 U ≤ sc eh0 N := hWq.trans (min_le_left _ _)
        have hWq' : sc (ehs + eds) N / min 1 U ≤ sc (ebHat (D.kind j)) N / min (U ^ (3 / 2 : ℝ)) 1 :=
          hWq.trans (min_le_right _ _)
        have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * tubeWidth N (sc (ebHat (D.kind j)) N) U := by
          unfold tubeWidth
          refine rp_min5 (hsc0 _) hq0 (le_trans hp ?_) (le_trans hp ?_)
          · linarith [hAW, hWh, hbb.1, hbb.2]
          · linarith [hAW, hWq', hbq, hbb.1]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hkind _ _ (memK _ j u hu hjO rfl hadd hw hv)))
      · have hWl := not_le.1 hWq
        have hb'W : sc (ebHat (D.kind j)) N ≤ sc (ehs + eds) N / min 1 U :=
          (le_min hbb.2 hbq).trans hWl.le
        have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * (sc (ehs + eds) N / min 1 U) := by
          linarith
        exact Finset.mem_union_right _ (memSh j u hu hjO hw hv)
  have hc := rp_union_real J (Tk Cls.primary) (Tk Cls.medium) (Tk Cls.secondary) Tadd Tsh hcovII
  rw [add_mul]
  linarith only [hc, hTk_card Cls.primary, hTk_card Cls.medium, hTk_card Cls.secondary, hTadd_card, hsh_card hII]

end ChaosF.Proofs
