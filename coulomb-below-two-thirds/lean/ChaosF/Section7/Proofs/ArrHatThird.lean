module

public import ChaosF.Section7.Proofs.ArrHatFinal
public import ChaosF.Section7.Proofs.MktThirdClass

/-! # Separated third labels of translated fine pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- A marked third label and its near impulse on the translated fine partner, at separation at least `R`. -/
theorem arr_hat_third (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) (hClass : arr_hat_Class P Bs T pad Cf cf κ χ)
    (hadj : arr_hat_Adj P Bs T pad Cf cf κ χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧ scRf L.nn ≤ L.I.pr F.E false (Z j) (Z k)),
          bn F L false Z S₀ j k ≤
        Λ₁ * (L.nn * scTau L.nn * scRho L.nn * L.f' * (charge L.nn / scRf L.nn * (L.h' / scTau L.nn))) := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct₀ mt₀ C₀ m₀ hC₀
  obtain ⟨Ct, hCt, mt, N₁, hcl⟩ := hClass 1 (a + 1 + 1) (by linarith) 4 14 1
  obtain ⟨C1, C2, hC1, hC2, N₂, hcnd⟩ := mkt_third_cond P hP Bs T pad Cf cf
  obtain ⟨Cj, hCj, mj, Nj, hAdj⟩ := hadj (a + 1 + 1) (by linarith)
  obtain ⟨N₄, hlev⟩ := tasm_level (10 * Cf)
  obtain ⟨N₆, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₇, hscales⟩ := pth_work_scales Cf
  let CC := 756 * Ct * C1 * C2 * (C₀ + 1) ^ 2 + Ct
  have hCC0 : 0 < CC := by unfold CC; positivity
  let mm := mt + 16 + 2 * m₀
  let m := max mm mj
  refine ⟨CC + Cj, 1, by linarith, one_pos, m, N₁ + N₂ + N₄ + N₆ + N₇ + Nj + 3, ?_⟩
  intro F N L hN hS hout
  have hL := hout.1
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog1 := tcl_log_ge_one N h3
  obtain ⟨hh'0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hρ0 : 0 < scRho N := Real.rpow_pos_of_pos hN0 _
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hτpad := (hpad F N (L.I.from' false) (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have := (hscales N (by omega) hS.two).1
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
    linarith
  -- the level
  have hlevel : 0 < L.I.h ∧ L.h' ≤ powScale (-204288) N ∧ dPlus L.I.h N ≤ L.I.h := by
    have hm (i j : ℤ) (hij : i ≤ j) : powScale i N ≤ powScale j N :=
      Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by norm_num [eta]))
    have hd : ∀ j : ℤ, -300000 ≤ j → dPlus (powScale j N) N ≤ powScale j N := by
      intro j hj
      have hj' : (-300000 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      unfold dPlus powScale
      have e1 : (N : ℝ) * (N : ℝ) ^ ((j : ℝ) * eta) = (N : ℝ) ^ (1 + (j : ℝ) * eta) := by
        rw [Real.rpow_add hN0, Real.rpow_one]
      rw [e1, ← Real.rpow_mul hN0.le]
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      simp only [eta]
      linarith
    have hpos : ∀ j : ℤ, 0 < powScale j N := fun j => Real.rpow_pos_of_pos hN0 _
    rcases hL.level with ⟨hh, -, -, hh'⟩ | ⟨hh, -, -, hh'⟩
    · have hh2 : L.I.h = powScale (-219583) N := hh
      refine ⟨hh2 ▸ hpos _, ?_, hh2 ▸ hd _ (by norm_num)⟩
      have e : L.h' = powScale (-204288) N := by
        rw [hh']
        change powScale 15295 N * powScale (-219583) N = _
        unfold powScale
        rw [← Real.rpow_add hN0]
        congr 1
        push_cast
        ring
      rw [e]
    · have hh2 : L.I.h = powScale (-260880) N := hh
      refine ⟨hh2 ▸ hpos _, ?_, hh2 ▸ hd _ (by norm_num)⟩
      have e : L.h' = powScale (-260880) N := hh'
      rw [e]
      exact hm _ _ (by norm_num)
  obtain ⟨hh0, hh'up, hdh⟩ := hlevel
  have hh'1 : L.h' ≤ 1 := by linarith
  have hab : L.I.a ≤ L.I.b := hL.order
  have hs : L.I.a ≤ L.I.from' false ∧ L.I.from' false ≤ L.I.b := ⟨le_rfl, hab⟩
  have hsp : L.I.from' false ∈ paddedWindow F.E.T pad := by
    change L.I.a ∈ paddedWindow F.E.T pad
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  -- the classes
  obtain ⟨lo, hlo⟩ : ∃ lo : ℝ, lo = scRf N / L.h' := ⟨_, rfl⟩
  have hlo0 : 0 < lo := by rw [hlo]; exact div_pos hR hh'0
  have hlo1 : lo ≤ 1 := by rw [hlo, div_le_one hh'0]; exact hRh
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * (6 : ℝ) * Real.log N⌉₊ + 1 := ⟨_, rfl⟩
  have hKlog : (K : ℝ) ≤ 14 * Real.log N := by
    rw [hK]
    refine (tasm_dyadic_card N h3 6 (by norm_num)).trans_eq ?_
    norm_num
  have hKN : (K : ℝ) ≤ (N : ℝ) ^ 4 := by
    have h1 := Real.log_le_self hN0.le
    have h2 : (14 : ℝ) ≤ (N : ℝ) ^ 3 :=
      (show (14 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
    have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
    have h5 : (N : ℝ) ^ 4 = (N : ℝ) ^ 3 * N := by ring
    linarith
  obtain ⟨u, hu⟩ : ∃ u : Fin K → ℝ, u = fun e : Fin K => min (lo * 2 ^ (e : ℕ)) (3 * logScale N ^ 2) := ⟨_, rfl⟩
  have hulo : ∀ e, lo ≤ u e := fun e => by
    rw [hu]
    exact le_min (le_mul_of_one_le_right hlo0.le (one_le_pow₀ (by norm_num))) (by linarith)
  have hu0 : ∀ e, 0 < u e := fun e => hlo0.trans_le (hulo e)
  have hu3 : ∀ e, u e ≤ 3 * logScale N ^ 2 := fun e => by rw [hu]; exact min_le_right _ _
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hS.ok.length hh'0
  have hsI : L.I.from' false ∈ Icc t₁ (t₁ + 8 * L.h') :=
    hwin _ hS.mem (by linarith [hs.1]) (by linarith [hs.2])
  have hcond := fun e : Fin K => hcnd F N L false t₁ (u e) (by omega) hS hRh hh'up ht1 ht2 hsI (hlo ▸ hulo e) (hu0 e).le
  obtain ⟨M, hM⟩ : ∃ M : Fin K → ℝ, M = fun e => (N : ℝ) ^ 3 * ((C1 * logScale N ^ 9 * L.h' * scRf N ^ 2) *
      (C2 * logScale N ^ 2 * L.h' * scRf N ^ 2 * u e ^ 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Fin K → (Fin 3 → Phase) → Prop, Q = fun D e w =>
      mkt_third_Q F N (L.I.from' false) t₁ (t₁ + 8 * L.h') D (u e) w := ⟨_, rfl⟩

  -- Enlarge the launch-distance constraint while moving only the fine partner.
  have hGp := hcl F N L (by omega) hS ⟨_, hout⟩
    (Fin K) (by rw [Fintype.card_fin]; exact hKN) (by rw [Fintype.card_fin, pow_one]; exact hKlog)
    (Q (30 * (logScale N ^ 2 * L.h'))) (Q (40 * (logScale N ^ 2 * L.h'))) M
    (by rw [hQ, hM]; exact hcond)
  have hAj := hAdj F N L (by omega) hS ⟨_, hout⟩
  refine arr_hat_mono (arr_hat_inter (a := a + 1) (tut_log_le_p N (by omega)).2 hGp hAj) ?_
  intro Zh ξ h
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨Oc, hOc, hcount⟩ := h.1
  obtain ⟨Oj, hOj, hAdjZ⟩ := h.2
  let O := Oc ∪ Oj
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  dsimp only
  intro S₀ hpr _
  have hCtCC : Ct ≤ CC := le_add_of_nonneg_left (by positivity)
  refine ⟨O, ?_, fun S S' hSS₀ hSO hSS hCo Λ₁ hΛ => ?_⟩
  · have hc : (Oc.card : ℝ) ≤ CC * logScale N ^ m * likelihoodScale N := by
      refine hOc.trans (mul_le_mul_of_nonneg_right ?_ hp0)
      exact mul_le_mul hCtCC ((pow_le_pow_left₀ (zero_le_one.trans hlog1) hlogL mt).trans
        (pow_le_pow_right₀ hL1 (by unfold m mm; omega))) (pow_nonneg (zero_le_one.trans hlog1) _) hCC0.le
    have hj : (Oj.card : ℝ) ≤ Cj * logScale N ^ m * likelihoodScale N :=
      hOj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL1 (le_max_right _ _)) hCj.le) hp0)
    have hcard : (O.card : ℝ) ≤ (Oc.card : ℝ) + Oj.card := by exact_mod_cast Finset.card_union_le Oc Oj
    linarith only [hcard, hc, hj]
  have hSOc (i : Fin N) (hi : i ∈ S) : i ∉ Oc := fun hi' => hSO i hi (Finset.mem_union_left _ hi')
  have hSOj (i : Fin N) (hi : i ∈ S) : i ∉ Oj := fun hi' => hSO i hi (Finset.mem_union_right _ hi')
  have hΛ' : CC * logScale N ^ (mt + 16 + 2 * m₀) ≤ Λ₁ := by
    refine (mul_le_mul ?_ (pow_le_pow_right₀ hL1 (le_max_left _ _)) (pow_nonneg hL0 _) (by linarith)).trans hΛ
    linarith
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hq0 : 0 ≤ 2 * (charge N / z') := by rw [hq]; positivity
  have hbn0 : ∀ j k : Fin N, 0 ≤ bn F L false Z S₀ j k := fun j k => by
    unfold bn
    split_ifs
    swap
    · exact le_rfl
    unfold Step.pb
    have h1 : 0 ≤ L.I.pr F.E false (Z j) (Z k) := by
      refine Real.sInf_nonneg ?_
      rintro x ⟨t, -, rfl⟩
      exact le_trans (norm_nonneg _) (le_max_right _ _)
    have h2 : 0 ≤ L.I.pu F.E false (Z j) (Z k) := le_trans (norm_nonneg _) (le_max_left _ _)
    exact div_nonneg (by rw [hq]; positivity) (mul_nonneg h1 h2)
  change ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j *
      ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧
        scRf N ≤ L.I.pr F.E false (Z j) (Z k)), bn F L false Z S₀ j k ≤
      Λ₁ * (N * scTau N * scRho N * L.f' * (charge N / scRf N * (L.h' / scTau N)))
  refine (tasm_sum_shell F L false Z κ hκ0.le y z z' hz0 (Icc L.I.b L.T') hzz hz'z S
    (fun i j => ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧
      scRf N ≤ L.I.pr F.E false (Z j) (Z k)), bn F L false Z S₀ j k)
    (fun i j => Finset.sum_nonneg fun k _ => hbn0 j k)).trans ?_
  have hne : ∀ i j : Fin N, ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧
        scRf N ≤ L.I.pr F.E false (Z j) (Z k)), bn F L false Z S₀ j k =
      ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧
        scRf N ≤ L.I.pr F.E false (Z j) (Z k) ∧ S7.Ne F L false Z S₀ j k), bn F L false Z S₀ j k := by
    intro i j
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hn : S7.Ne F L false Z S₀ j k
    · simp only [hn, and_true]
    · have : bn F L false Z S₀ j k = 0 := by unfold bn; rw [ite_eq_right hn]
      simp [this]
  simp only [hne]
  obtain ⟨W, hW⟩ : ∃ W : Fin K → ℝ, W = fun e => charge N / (scRf N * u e) := ⟨_, rfl⟩
  have hW0 : ∀ e, 0 ≤ W e := fun e => by
    have := hu0 e
    rw [hW, hq]; positivity
  have hsw : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hpr.speed _ (hSS₀ hi)
  have hself : ∀ w : Phase, F.E.φ (L.I.from' false) (L.I.from' false) w = w := fun w => hS.env.flow.self _ hsp w
  have hwinI : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have habθ : Icc L.I.a L.I.b ⊆ Icc F.α F.θ :=
    fun _ ht => ⟨hL.start.trans ht.1, ht.2.trans (hL.suffix.trans hL.stop)⟩
  -- the geometry of a triple
  have hgeo : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, Marked' F L false Z i k → scRf N ≤ L.I.pr F.E false (Z j) (Z k) →
      S7.Ne F L false Z S₀ j k → ‖(Z i).1 - (Z j).1‖ ≤ 30 * (logScale N ^ 2 * L.h') ∧
        lo ≤ L.I.pu F.E false (Z j) (Z k) ∧ L.I.pu F.E false (Z j) (Z k) ≤ 3 * logScale N ^ 2 := by
    intro i hi j hj k hk hmk hRr hn
    have hsI' : L.I.from' false ∈ Icc F.α (F.α + scTau N) := hwinI hS.mem
    have hdr : ∀ x ∈ S, ∀ t₀ ∈ Icc F.α (F.α + scTau N), ∀ t ∈ Icc F.α (F.α + scTau N),
        ‖(F.E.φ t (L.I.from' false) (Z x)).1 - (F.E.φ t₀ (L.I.from' false) (Z x)).1‖ ≤
          2 * logScale N ^ 2 * |t - t₀| := fun x hx t₀ ht₀ t ht =>
      tasm_pos_drift _ P Bs T pad Cf cf hS (Z x) hτpad _ (by linarith [hsw x hx]) t₀ t ht₀ ht
    have hr0 : 0 < L.I.pr F.E false (Z j) (Z k) := hR.trans_le hRr
    have hrd : L.I.pr F.E false (Z j) (Z k) ≤ dPlus L.I.h N := hn.2.2.2
    have h5R : scRf N ≤ logScale N ^ 2 * L.h' := hRh.trans (le_mul_of_one_le_left hh'0.le hL2)
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨t, ht, hta, htb, hx⟩ := hmk
      have htI := hwinI ht
      have hxik : ‖(F.E.φ t (L.I.from' false) (Z i)).1 - (F.E.φ t (L.I.from' false) (Z k)).1‖ ≤ 5 * scRf N := hx
      have hts : |L.I.from' false - t| ≤ 4 * L.h' :=
        abs_le.2 ⟨by linarith [hL.len, hs.1], by linarith [hL.len, hs.2]⟩
      have h1 := hdr i hi t htI _ hsI'
      have h2 := hdr k hk t htI _ hsI'
      rw [hself] at h1 h2
      have h4 := mul_le_mul_of_nonneg_left hts (show 0 ≤ 2 * logScale N ^ 2 by positivity)
      obtain ⟨v, ⟨t', ht', rfl⟩, hv⟩ := Real.lt_sInf_add_pos
        (s := (fun u => max (F.E.ε N) ‖(L.I.path F.E false u (Z j)).1 - (L.I.path F.E false u (Z k)).1‖) ''
          Icc L.I.a L.I.b) ((nonempty_Icc.2 hab).image _) hR
      have h6 : ‖(F.E.φ t' (L.I.from' false) (Z j)).1 - (F.E.φ t' (L.I.from' false) (Z k)).1‖ <
          L.I.pr F.E false (Z j) (Z k) + scRf N := (le_max_right _ _).trans_lt hv
      have ht'I := hwinI (habθ ht')
      have h7 := hdr j hj t' ht'I _ hsI'
      have h8' := hdr k hk t' ht'I _ hsI'
      rw [hself] at h7 h8'
      have hts' : |L.I.from' false - t'| ≤ L.h' :=
        abs_le.2 ⟨by linarith [hL.len, hs.1, ht'.2], by linarith [hL.len, hs.2, ht'.1]⟩
      have h9 := mul_le_mul_of_nonneg_left hts' (show 0 ≤ 2 * logScale N ^ 2 by positivity)
      obtain ⟨xi, hxi⟩ : ∃ x : Pos, x = (F.E.φ t (L.I.from' false) (Z i)).1 := ⟨_, rfl⟩
      obtain ⟨xk, hxk⟩ : ∃ x : Pos, x = (F.E.φ t (L.I.from' false) (Z k)).1 := ⟨_, rfl⟩
      obtain ⟨yk, hyk⟩ : ∃ x : Pos, x = (F.E.φ t' (L.I.from' false) (Z k)).1 := ⟨_, rfl⟩
      obtain ⟨yj, hyj⟩ : ∃ x : Pos, x = (F.E.φ t' (L.I.from' false) (Z j)).1 := ⟨_, rfl⟩
      rw [← hxi, ← dist_eq_norm] at h1
      rw [← hxk, ← dist_eq_norm] at h2
      rw [← hxi, ← hxk, ← dist_eq_norm] at hxik
      rw [← hyj, ← hyk, ← dist_eq_norm] at h6
      rw [← hyj, ← dist_eq_norm] at h7
      rw [← hyk, ← dist_eq_norm] at h8'
      have t1 := dist_triangle (Z i).1 xi (Z j).1
      have t2 := dist_triangle xi xk (Z j).1
      have t3 := dist_triangle xk (Z k).1 (Z j).1
      have t4 := dist_triangle (Z k).1 yk (Z j).1
      have t5 := dist_triangle yk yj (Z j).1
      rw [dist_comm xk (Z k).1] at t3
      rw [dist_comm yk yj] at t5
      rw [dist_comm yj (Z j).1] at t5
      rw [← dist_eq_norm]
      have h10 : dPlus L.I.h N ≤ logScale N ^ 2 * L.h' :=
        (hdh.trans hhh).trans (le_mul_of_one_le_left hh'0.le hL2)
      linarith
    · have h1 : L.I.pr F.E false (Z j) (Z k) / L.I.h ≤ L.I.pu F.E false (Z j) (Z k) := le_max_right _ _
      refine le_trans ?_ h1
      rw [hlo]
      exact div_le_div₀ hr0.le hRr hh0 hhh
    · refine max_le ?_ ?_
      · have := norm_sub_le (Z j).2 (Z k).2
        linarith [hsw j hj, hsw k hk]
      · rw [div_le_iff₀ hh0]
        have h1 := hrd.trans hdh
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 3 * logScale N ^ 2 by linarith) hh0.le
        linarith
  have hcov := tasm_weighted_triple Finset.univ S (Fine F L false Z y κ z' (Icc L.I.b L.T'))
    (fun i j k => Marked' F L false Z i k ∧ scRf N ≤ L.I.pr F.E false (Z j) (Z k) ∧ S7.Ne F L false Z S₀ j k)
    (fun e _ j k => u e ≤ L.I.pu F.E false (Z j) (Z k) ∧ L.I.pu F.E false (Z j) (Z k) ≤ 2 * u e)
    (fun _ j k => bn F L false Z S₀ j k) W
    (fun e _ => hW0 e) (fun i hi j hj k hk _ _ _ _ hm => by
      obtain ⟨hmk, hRr, hn⟩ := hm
      obtain ⟨-, hdlo, hd3⟩ := hgeo i hi j hj k hk hmk hRr hn
      obtain ⟨d, hd⟩ : ∃ d : ℝ, d = L.I.pu F.E false (Z j) (Z k) := ⟨_, rfl⟩
      rw [← hd] at hdlo hd3
      have hdN : d ≤ lo * (N : ℝ) ^ (6 : ℝ) := by
        have hR1 : (N : ℝ)⁻¹ ≤ scRf N := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
        have hRlo : scRf N ≤ lo := by
          rw [hlo, le_div_iff₀ hh'0]; exact mul_le_of_le_one_right hR.le hh'1
        have hLN : logScale N ≤ 2 * N := Real.log_le_self (by positivity)
        have hN3' : (12 : ℝ) ≤ (N : ℝ) ^ 3 :=
          (show (12 : ℝ) ≤ 3 ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hN3 3)
        have h12 : 3 * logScale N ^ 2 ≤ (N : ℝ) ^ 5 := by
          have h1 := pow_le_pow_left₀ hL0 hLN 2
          have h2 := mul_le_mul_of_nonneg_right hN3' (sq_nonneg (N : ℝ))
          have e1 : (N : ℝ) ^ 5 = (N : ℝ) ^ 3 * (N : ℝ) ^ 2 := by ring
          have e2 : (2 * (N : ℝ)) ^ 2 = 4 * (N : ℝ) ^ 2 := by ring
          linarith
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        refine hd3.trans (h12.trans ?_)
        have e1 : (N : ℝ) ^ 5 = (N : ℝ)⁻¹ * (N : ℝ) ^ 6 := by field_simp
        rw [e1]
        exact mul_le_mul_of_nonneg_right (hR1.trans hRlo) (pow_nonneg hN0.le _)
      obtain ⟨e, heK, he1, he2⟩ := tasm_dyadic N h3 6 lo d hlo0 hdlo hdN
      rw [← hK] at heK
      have hue : u ⟨e, heK⟩ = lo * 2 ^ e := by rw [hu]; exact min_eq_left (he1.trans hd3)
      have h2u : d ≤ 2 * u ⟨e, heK⟩ := by
        rw [hue]; exact he2.trans (le_of_eq (by rw [pow_succ]; ring))
      have hud : u ⟨e, heK⟩ ≤ d := hue ▸ he1
      refine ⟨⟨e, heK⟩, Finset.mem_univ _, ⟨hd ▸ hud, hd ▸ h2u⟩, ?_⟩
      have hue0 := hu0 ⟨e, heK⟩
      unfold bn
      rw [ite_eq_left hn, hW]
      unfold Step.pb
      rw [← hd]
      exact div_le_div_of_nonneg_left (by rw [hq]; positivity) (mul_pos hR hue0)
        (mul_le_mul hRr hud hue0.le (hR.le.trans hRr)))
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hcov hq0).trans ?_)
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter]
    · rfl
  -- each class
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) * scRho N * L.h' ^ 2 * scRf N := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 54 * Ct * C1 * C2 * (C₀ + 1) ^ 2 * logScale N ^ (15 + 2 * m₀) * Y := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 _)) hY0
  have hclass : ∀ e ∈ Finset.univ, 2 * (charge N / z') * (W e * ((tasm_tri S
      (Fine F L false Z y κ z' (Icc L.I.b L.T')) fun i j k =>
        (Marked' F L false Z i k ∧ scRf N ≤ L.I.pr F.E false (Z j) (Z k) ∧ S7.Ne F L false Z S₀ j k) ∧
        (u e ≤ L.I.pu F.E false (Z j) (Z k) ∧ L.I.pu F.E false (Z j) (Z k) ≤ 2 * u e)).card : ℝ)) ≤ B := by
    intro e _
    obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = tasm_tri S (Fine F L false Z y κ z' (Icc L.I.b L.T'))
        (fun i j k => (Marked' F L false Z i k ∧ scRf N ≤ L.I.pr F.E false (Z j) (Z k) ∧ S7.Ne F L false Z S₀ j k) ∧
          (u e ≤ L.I.pu F.E false (Z j) (Z k) ∧ L.I.pu F.E false (Z j) (Z k) ≤ 2 * u e)) := ⟨_, rfl⟩
    rw [← h𝒮]
    obtain ⟨hdeg, hDb⟩ : (∀ v, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2) ∧
        ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) ≤ 3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀) := by
      have h := fun v => arr_hat_tri_degree F L Z y κ z' C₀ m₀ hC₀.le hL1 S' hCo S hSS
        (fun i hi j hj => hAdjZ z' hz'ρ i (hSOj i hi) j (hSOj j hj)) (fun i j k => (Marked' F L false Z i k ∧ scRf N ≤ L.I.pr F.E false (Z j) (Z k) ∧
          S7.Ne F L false Z S₀ j k) ∧
          (u e ≤ L.I.pu F.E false (Z j) (Z k) ∧ L.I.pu F.E false (Z j) (Z k) ≤ 2 * u e))
        (fun i j k ⟨⟨⟨t, ht, _, _, hx⟩, _⟩, _⟩ => ⟨t, ht, hx.trans (by linarith)⟩) v
      refine ⟨fun v => ?_, (h ⟨0, by omega⟩).2⟩
      rw [h𝒮]; exact (h v).1
    have hc := hcount e z' hz' 𝒮 (fun τ hτ i => by
        rw [h𝒮] at hτ
        exact hSOc _ ((tasm_mem_tri.1 hτ).2.1 i))
      (fun τ hτ => by
        rw [h𝒮] at hτ
        obtain ⟨hinj, hmem, hfine, ⟨hmk, hRr, hn⟩, -, h2u⟩ := tasm_mem_tri.1 hτ
        refine ⟨hinj, hfine, ?_⟩
        obtain ⟨hd, -, -⟩ := hgeo _ (hmem 0) _ (hmem 1) _ (hmem 2) hmk hRr hn
        rw [hQ]
        unfold mkt_third_Q
        refine ⟨fun k => hsw _ (hmem k), hd, (le_max_left _ _).trans h2u, ?_⟩
        obtain ⟨t, ht, hta, htb, hx⟩ := hmk
        exact ⟨t, hwin t ht hta htb, hx⟩)
      _ hdeg
    have hU0 := hu0 e
    have hWe := hW0 e
    have hMe : 0 ≤ M e := by rw [hM]; exact (hcond e).2.2.1
    have hc' : (𝒮.card : ℝ) ≤ Ct * ((z' / scRf N) ^ 2 * M e) * (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀)) :=
      hc.trans (mul_le_mul_of_nonneg_left hDb (mul_nonneg hCt.le (mul_nonneg (sq_nonneg _) hMe)))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc' hWe) hq0).trans ?_
    have e1 : 2 * (charge N / z') * (W e * (Ct * ((z' / scRf N) ^ 2 * M e) *
          (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀))))
        = (6 * Ct * C1 * C2 * (C₀ + 1) ^ 2 * logScale N ^ (11 + 2 * m₀) * u e ^ 2) *
          ((N : ℝ) * z' * L.h' ^ 2 * scRf N) := by
      rw [hW, hM, hq]
      simp only
      rw [pow_add _ 11]
      field_simp
      ring
    rw [e1, hB]
    have hu2 : u e ^ 2 ≤ 9 * logScale N ^ 4 :=
      (pow_le_pow_left₀ hU0.le (hu3 e) 2).trans (le_of_eq (by ring))
    have hzY : (N : ℝ) * z' * L.h' ^ 2 * scRf N ≤ Y := by
      rw [hY]; gcongr
    have h0 : 0 ≤ 6 * Ct * C1 * C2 * (C₀ + 1) ^ 2 * logScale N ^ (11 + 2 * m₀) :=
      mul_nonneg (by positivity) (pow_nonneg hL0 _)
    refine mul_le_mul ?_ hzY (by positivity) (mul_nonneg (by positivity) (pow_nonneg hL0 _))
    refine (mul_le_mul_of_nonneg_left hu2 h0).trans (le_of_eq ?_)
    rw [show 15 + 2 * m₀ = 11 + 2 * m₀ + 4 by omega, pow_add _ (11 + 2 * m₀)]
    ring
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hclass).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKL : (K : ℝ) ≤ 14 * logScale N := by linarith
  refine (mul_le_mul_of_nonneg_right hKL hB0).trans ?_
  have hYρ : (N : ℝ) * scTau N * scRho N * L.f' * (charge N / scRf N * (L.h' / scTau N)) = Y := by
    rw [hY, hq]; unfold Restart.f'; field_simp
  rw [hYρ]
  have h1 : 14 * logScale N * B ≤ (CC * logScale N ^ (mt + 16 + 2 * m₀)) * Y := by
    have h2 : logScale N ^ (16 + 2 * m₀) ≤ logScale N ^ (mt + 16 + 2 * m₀) := pow_le_pow_right₀ hL1 (by omega)
    have h3' : 756 * Ct * C1 * C2 * (C₀ + 1) ^ 2 ≤ CC := le_add_of_nonneg_right hCt.le
    have e1 : 14 * logScale N * B = (756 * Ct * C1 * C2 * (C₀ + 1) ^ 2) * logScale N ^ (16 + 2 * m₀) * Y := by
      rw [hB, show 16 + 2 * m₀ = 15 + 2 * m₀ + 1 by omega, pow_succ]; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h3' h2 (pow_nonneg hL0 _) hCC0.le) hY0
  exact h1.trans (mul_le_mul_of_nonneg_right hΛ' hY0)

/-- The third-label estimate on the common translated array law. -/
theorem arr_hat_marker_third (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L false Z y κ z (Icc L.I.b L.T') i j *
        ∑ k ∈ ((S.erase i).erase j).filter (fun k => Marked' F L false Z i k ∧ scRf L.nn ≤ L.I.pr F.E false (Z j) (Z k)),
          bn F L false Z S₀ j k ≤
        Λ₁ * (L.nn * scTau L.nn * scRho L.nn * L.f' * (charge L.nn / scRf L.nn * (L.h' / scTau L.nn))) :=
  arr_hat_assemble hP ha (arr_hat_third P hP Bs T pad Cf cf κ a χ hκ ha
    (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ))

end ChaosF.Proofs
