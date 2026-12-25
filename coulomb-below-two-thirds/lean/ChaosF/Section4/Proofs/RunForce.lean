module

public import ChaosF.Section4.Proofs.RunA
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.RunPhys
public import ChaosF.Section7.Proofs.OutFarSample
public import ChaosF.Section9.Proofs.OmiMesh
public import ChaosF.Section9.Proofs.OmiScales
public import ChaosF.Section9.Proofs.OmiSample
public import ChaosF.Section9.Proofs.LngAForceSharp
public import ChaosF.Section9.Proofs.LngAReadyBox
public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 4: piece 1 of `run_exists` (force tests on the blocks; prefix `rf_`, theorem `run_force_piece_pf`) -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S3 S9

private lemma rf_budget {A B d p : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (hp : 0 ≤ p) :
    A * (d + p / d ^ 2) + B * (6 * d + p / (d / 4) ^ 2) ≤
      (A + 16 * B) * (d + Real.sqrt (p / d) + p / d ^ 2) := by
  have he : p / (d / 4) ^ 2 = 16 * (p / d ^ 2) := by field_simp; ring
  rw [he]
  linarith [mul_nonneg (show 0 ≤ A + 16 * B by positivity) (Real.sqrt_nonneg (p / d)),
    mul_pos hB hd]

/-- Pointwise force tests at the radius `sc eb N` (the analogue of `lngA_force_point`). -/
theorem rf_force_point (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a 11 fun Z te => ∀ t ∈ Icc 0 te, ∀ j,
        let d := sc eb N
        let S := Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Z t i).1 - (Z t j).1‖)
        ‖charge N • ∑ i ∈ S, E.K N ((Z t j).1 - (Z t i).1) - ChaosF.E E.f t (Z t j).1‖ ≤
          C * (d + Real.sqrt (likelihoodScale N * charge N / d) + likelihoodScale N * charge N / d ^ 2) ∧
        (∑ i ∈ S, Sparse.pairF E.ζ (E.ε N) (Z t) i j) ≤ C := by
  obtain ⟨χ, hχ⟩ := RepulsiveChaos.radialCutoff_exists
  obtain ⟨A, hA, Na, hrow⟩ := out_far_sample χ hχ T pad Cf cf (a + 1 + 1) (by linarith)
  obtain ⟨B, hB, Nb, habs⟩ := omi_sample Cf cf (a + 1 + 1) (by linarith)
  obtain ⟨Nm, htest⟩ := omi_tested T pad Cf cf a ha
  obtain ⟨Nh, hh16⟩ := lp_absorb 16 (1 / 1000) (by norm_num)
  obtain ⟨Nd, hd4⟩ := lp_absorb 4 (eb + 2 / 5) (by norm_num [eb, eta])
  obtain ⟨Nc, hc6⟩ := lp_absorb 6 (-eb) (by norm_num [eb, eta])
  refine ⟨A + 16 * B, by positivity, Na + Nb + Nm + Nh + Nd + Nc, ?_⟩
  intro E hE hT N hlarge hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hnpos : (0 : ℝ) < N := by linarith
  have h16 : 16 ≤ sc (1 / 1000) N := hh16 N (by omega)
  have h4 : 4 ≤ sc (eb + 2 / 5) N := hd4 N (by omega)
  have h6 : 6 ≤ sc (-eb) N := hc6 N (by omega)
  let d := sc eb N
  have hlo : sc (-2 / 5) N ≤ d := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eb, eta])
  have hhi : d ≤ sc (-39 / 100) N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eb, eta])
  have hd1 : d ≤ 1 := hhi.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  obtain ⟨hd, hqd, _, he, hcube, _⟩ := omi_scale_common hN h16 hE.beta hlo hhi
  have hsplit : sc eb N = sc (-2 / 5) N * sc (eb + 2 / 5) N := by
    unfold sc; rw [← Real.rpow_add hnpos]; congr 1; ring
  have hs1 : 0 < sc (-2 / 5) N := Real.rpow_pos_of_pos hnpos _
  have hlo' : sc (-2 / 5) N ≤ d / 4 := by
    have := mul_le_mul_of_nonneg_left h4 hs1.le
    change sc eb N = _ at hsplit
    nlinarith
  have hhi' : d / 4 ≤ sc (-39 / 100) N := by linarith
  obtain ⟨hd', hqd', hq5', he', hcube', hratio'⟩ := omi_scale_common hN h16 hE.beta hlo' hhi'
  have hsc6 : d * sc (-eb) N = 1 := by
    show sc eb N * sc (-eb) N = 1
    unfold sc; rw [← Real.rpow_add hnpos]; simp
  have h6d : 6 * d ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h6 hd.le]
  have hD2 : 2 * (d / 4) ≤ 6 * d := by linarith
  let Q := fun (t : ℝ) (Y : Config N) => ∀ j,
        let d := sc eb N
        let S := Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Y i).1 - (Y j).1‖)
        ‖charge N • ∑ i ∈ S, E.K N ((Y j).1 - (Y i).1) - ChaosF.E E.f t (Y j).1‖ ≤
          (A + 16 * B) * (d + Real.sqrt (likelihoodScale N * charge N / d) + likelihoodScale N * charge N / d ^ 2) ∧
        (∑ i ∈ S, Sparse.pairF E.ζ (E.ε N) Y i j) ≤ (A + 16 * B)
  refine htest E hE hT N (by omega) hN Q ?_
  intro s hs
  obtain ⟨G, hG, hg⟩ := hrow E hE hT N (by omega) hN d hqd he hd1 hcube s hs
  obtain ⟨H, hH, hh⟩ := habs hE (by omega : Nb ≤ N) hN (d / 4) (6 * d) hd' hq5' he' hD2 h6d hcube' hratio' s hs
  refine ⟨G ∩ H, out_grid_inter hN _ _ _ _ hG hH, ?_⟩
  intro X hx t ht hgap Y hY j
  have hp : 0 ≤ likelihoodScale N * charge N := by unfold likelihoodScale charge; positivity
  constructor
  · refine (lngA_force_sharp (ζ := E.ζ) (ε := E.ε N) hχ hd hN E.f t Y j).trans ?_
    refine le_trans (add_le_add (hg _ hx.1 t ht hgap Y hY j) ?_) (rf_budget hA hB hd hp)
    let S := Finset.univ.filter (fun i => i ≠ j ∧ d / 4 ≤ ‖(Y j).1 - (Y i).1‖ ∧ ‖(Y j).1 - (Y i).1‖ ≤ d)
    have hs' (i) (hi : i ∈ S) := (Finset.mem_filter.mp hi).2
    exact (hh _ hx.2 Y hY j S (fun i hi => ⟨(hs' i hi).1, (hs' i hi).2.1⟩)).2
      (fun i hi => by linarith [(hs' i hi).2.2])
  · let S := Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Y i).1 - (Y j).1‖)
    have hs' (i) (hi : i ∈ S) : i ≠ j ∧ d / 4 ≤ ‖(Y j).1 - (Y i).1‖ := by
      obtain ⟨hne, hi'⟩ := (Finset.mem_filter.mp hi).2
      rw [norm_sub_rev]
      exact ⟨hne, by linarith⟩
    refine le_trans (le_of_eq ?_) ((hh _ hx.2 Y hY j S hs').1.trans (by linarith))
    refine Finset.sum_congr rfl fun i _ => ?_
    change charge N * ‖coreForce E.ζ (E.ε N) ((Y i).1 - (Y j).1)‖ =
      charge N * ‖coreForce E.ζ (E.ε N) ((Y j).1 - (Y i).1)‖
    rw [← neg_sub (Y j).1 (Y i).1, xt_coreForce_neg, norm_neg]

/-- `⌈T / scBigH N⌉₊ ≤ N²` for `N` large (uniformly for `T` in bounded sets). -/
lemma rf_card (T : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → (⌈T / scBigH N⌉₊ : ℝ) ≤ (N : ℝ) ^ 2 := by
  obtain ⟨N₁, h⟩ := lp_absorb (2 * (|T| + 1)) (2 - 173979 * eta) (by norm_num [eta])
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hR := h N hN
  have hsP : scBigH N * (N : ℝ) ^ (173979 * eta) = 1 := by
    unfold scBigH powScale
    rw [← Real.rpow_add hnpos]
    have : ((-173979 : ℤ) : ℝ) * eta + 173979 * eta = 0 := by norm_num [eta]
    rw [this, Real.rpow_zero]
  have hPpos : 1 ≤ (N : ℝ) ^ (173979 * eta) := Real.one_le_rpow hn1 (by norm_num [eta])
  have hPN : (N : ℝ) ^ (2 - 173979 * eta) * (N : ℝ) ^ (173979 * eta) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_add hnpos, show (2 - 173979 * eta) + 173979 * eta = (2 : ℝ) by ring, Real.rpow_two]
  have hx : T / scBigH N = T * (N : ℝ) ^ (173979 * eta) := by
    have hs0 : scBigH N ≠ 0 := (rp_scBigH_pos N hN2).ne'
    rw [div_eq_iff hs0]
    calc T = T * (scBigH N * (N : ℝ) ^ (173979 * eta)) := by rw [hsP, mul_one]
      _ = T * (N : ℝ) ^ (173979 * eta) * scBigH N := by ring
  rw [hx]
  rcases le_or_gt (T * (N : ℝ) ^ (173979 * eta)) 0 with hx0 | hx0
  · rw [Nat.ceil_eq_zero.mpr hx0]
    simp
  · have hc := Nat.ceil_lt_add_one hx0.le
    have hxle : T * (N : ℝ) ^ (173979 * eta) ≤ |T| * (N : ℝ) ^ (173979 * eta) :=
      mul_le_mul_of_nonneg_right (le_abs_self T) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hR (show (0 : ℝ) ≤ (N : ℝ) ^ (173979 * eta) by linarith)
    have hpos : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
    have hT1 : |T| * (N : ℝ) ^ (173979 * eta) + (N : ℝ) ^ (173979 * eta) ≤ 2 * (|T| + 1) * (N : ℝ) ^ (173979 * eta) := by
      nlinarith [abs_nonneg T]
    linarith

/-- The block starts form a set of at most `N²` times on which the box test holds (the box of `lngA_ready_box`). -/
lemma rf_box_tested (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a 2 fun Z te => ∀ l < nSteps (blockLen E.T N) te, ∀ i, ‖Z (startOf (blockLen E.T N) l) i‖ ≤ (N : ℝ) ^ 2 := by
  obtain ⟨Nb, hb⟩ := lngA_ready_box T pad Cf cf a ha
  obtain ⟨Nc, hc⟩ := rf_card T
  refine ⟨max Nb (max Nc 2), fun E hE hT N hN hN2 => ?_⟩
  have hNb : Nb ≤ N := (le_max_left _ _).trans hN
  have hNc : Nc ≤ N := ((le_max_left Nc 2).trans (le_max_right Nb (max Nc 2))).trans hN
  have hbx := hb E.f (hT ▸ hE.data) N hNb hN2
  have hTpos : 0 < E.T := hE.data.T_pos
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hMle : (⌈E.T / scBigH N⌉₊ : ℝ) ≤ (N : ℝ) ^ 2 := by rw [hT]; exact hc N hNc hN2
  set M := ⌈E.T / scBigH N⌉₊ with hMdef
  have hMpos : 0 < M := Nat.ceil_pos.mpr (div_pos hTpos (rp_scBigH_pos N hN2))
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hLdef : blockLen E.T N = E.T / M := rfl
  have hLpos : 0 < blockLen E.T N := by rw [hLdef]; exact div_pos hTpos hMr
  have hTL : E.T / blockLen E.T N = M := by
    rw [hLdef]; field_simp
  have hceil : ∀ x : ℝ, x ≤ E.T / blockLen E.T N → ⌈x⌉₊ ≤ M := fun x hx => by
    rw [hTL] at hx
    exact Nat.ceil_le.mpr (by exact_mod_cast hx)
  refine ⟨(Finset.range M).image (fun l : ℕ => (l : ℝ) * blockLen E.T N), fun _ => {Z | ∀ i, ‖Z i‖ ≤ (N : ℝ) ^ 2}, ?_, ?_, ?_⟩
  · calc (((Finset.range M).image (fun l : ℕ => (l : ℝ) * blockLen E.T N)).card : ℝ)
        ≤ ((Finset.range M).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = (M : ℝ) := by rw [Finset.card_range]
      _ ≤ (N : ℝ) ^ 2 := hMle
  · intro s hs
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hs
    have hl' : (l : ℝ) + 1 ≤ M := by exact_mod_cast Finset.mem_range.mp hl
    have hle : ((l : ℝ) + 1) * blockLen E.T N ≤ E.T := by
      rw [← hTL] at hl'
      exact (le_div_iff₀ hLpos).mp hl'
    have hs0 : (0 : ℝ) ≤ (l : ℝ) * blockLen E.T N := mul_nonneg (Nat.cast_nonneg _) hLpos.le
    refine ⟨⟨hs0, by nlinarith⟩, ?_⟩
    exact hbx _ ⟨hs0, by nlinarith⟩
  · intro te hte Z _ hz
    have hte' : te ≤ E.T := by
      obtain ⟨k, hk⟩ := hte
      rw [hk]
      exact min_le_left _ _
    intro l hl i
    unfold nSteps at hl
    have hl2 : l < M := by
      have := lt_of_lt_of_le hl (hceil (te / blockLen E.T N) (div_le_div_of_nonneg_right hte' hLpos.le))
      exact this
    have hlt : (l : ℝ) < te / blockLen E.T N := Nat.lt_ceil.mp hl
    have hle : (l : ℝ) * blockLen E.T N < te := (lt_div_iff₀ hLpos).mp hlt
    have hmem : startOf (blockLen E.T N) l ∈ (Finset.range M).image (fun l : ℕ => (l : ℝ) * blockLen E.T N) :=
      Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl2, rfl⟩
    exact hz _ hmem hle.le i

/-- Piece 1 (force tests, from the exterior estimates as in `lngA_force_tests`): on every block, for all `CR ≥ CR₁`, the force tests
and the polynomial box. -/
theorem run_force_piece_pf (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ m₁ : ℕ, ∃ CR₁ : ℝ, ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ l < nSteps (blockLen E.T N) te, ∀ (k : ℝ) (m₀ : ℕ) (O : Finset (Fin N)),
        (∀ i, ‖(blk E Z te k m₀ O l).γ 0 i‖ ≤ (N : ℝ) ^ 2) ∧
        ∀ CR : ℝ, CR₁ ≤ CR → Block.ForceTests E.f (blk E Z te k m₀ O l) (CR * logScale N ^ m₁) CR := by
  obtain ⟨C, hC, Nf, hforce⟩ := rf_force_point T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Nb, hbox⟩ := rf_box_tested T pad Cf cf (a + 1) (by linarith)
  refine ⟨0, C, max 11 2 + 1, Nf + Nb, ?_⟩
  intro E hE hT N hN hN2
  have hNf : Nf ≤ N := by omega
  have hNb : Nb ≤ N := by omega
  have hf := hforce E hE hT N hNf hN2
  have hb := hbox E hE hT N hNb hN2
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  obtain ⟨S, G, hS, hG, h⟩ := tested_and_proof hN2 (a := a) le_rfl hf hb hp
  refine ⟨S, G, hS, hG, ?_⟩
  intro te hte Z hZ hgood l hl k m₀ O
  obtain ⟨hF, hB⟩ := h te hte Z hZ hgood
  have hTpos : 0 < E.T := hE.data.T_pos
  have hLpos : 0 < blockLen E.T N := by
    unfold blockLen
    apply div_pos hTpos
    exact_mod_cast Nat.ceil_pos.mpr (div_pos hTpos (rp_scBigH_pos N hN2))
  have hδ : 0 ≤ (N : ℝ) ^ (-10 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hCR0 : 0 ≤ C := hC.le
  refine ⟨fun i => ?_, fun CR hCR => ?_⟩
  · show ‖Z (startOf (blockLen E.T N) l + 0) i‖ ≤ _
    rw [add_zero]
    exact hB l hl i
  · rw [pow_zero, mul_one]
    have htime : ∀ u ∈ Icc 0 (blk E Z te k m₀ O l).tf,
        startOf (blockLen E.T N) l + u ∈ Icc 0 te := by
      intro u hu
      have hu2 : u ≤ endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l := hu.2
      have hend : endOf (blockLen E.T N) te l ≤ te := min_le_right _ _
      have hs0 : 0 ≤ startOf (blockLen E.T N) l := mul_nonneg (Nat.cast_nonneg _) hLpos.le
      exact ⟨by linarith [hu.1], by linarith⟩
    have hM : 0 ≤ sc eb N + Real.sqrt (likelihoodScale N * charge N / sc eb N) +
        likelihoodScale N * charge N / sc eb N ^ 2 := by
      unfold sc likelihoodScale charge; positivity
    have hC' : 0 ≤ CR := le_trans hCR0 hCR
    constructor
    · intro j t₁ ht₁ t₂ ht₂
      refine omi_integral ht₂.1 hC' hM hδ _ ?_
      intro u hu
      have hu' : u ∈ Icc 0 (blk E Z te k m₀ O l).tf := ⟨le_trans ht₁.1 hu.1, le_trans hu.2 ht₂.2⟩
      exact le_trans ((hF _ (htime u hu') j).1) (mul_le_mul_of_nonneg_right hCR hM)
    · intro j t₁ ht₁ t₂ ht₂
      refine le_of_le_of_eq (omi_integral ht₂.1 hC' zero_le_one hδ _ ?_) (mul_one _)
      intro u hu
      have hu' : u ∈ Icc 0 (blk E Z te k m₀ O l).tf := ⟨le_trans ht₁.1 hu.1, le_trans hu.2 ht₂.2⟩
      rw [mul_one]
      exact le_trans (hF _ (htime u hu') j).2 hCR

end ChaosF.Proofs

end
