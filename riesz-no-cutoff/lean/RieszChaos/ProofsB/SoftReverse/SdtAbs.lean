module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdtAbsPow

/-! # The abstract pair estimate (prefix `sdt_`)

For a probability space with two random positions `X, Y` whose joint law has
`ν{‖X‖ ≤ a, ‖Y‖ ≤ b} ≤ V min(a,b)^3` and `≤ V(ab)^3/h^3`, the envelopes `E_p(X) E_q(Y)`
(`p, q < 3 < p+q`) are integrable with integral `≤ C' (d+h)^{-(p+q-3)}`, `C'` depending on `p, q, V` only. -/

@[expose] public section

open MeasureTheory Set Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Mass of one shell pair, in the form used by the sums. -/
lemma sdt_mass_bound {m : ℝ≥0∞} (V h d a b : ℝ) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hdab : d ≤ max a b)
    (h1 : m ≤ ENNReal.ofReal (V * (min a b) ^ 3))
    (h2 : 0 < h → m ≤ ENNReal.ofReal (V * (a * b) ^ 3 / h ^ 3)) :
    m ≤ ENNReal.ofReal (V * (min a b) ^ 3 * min 1 ((max a b / max h d) ^ 3)) := by
  rcases le_or_gt h d with hhd | hhd
  · rw [max_eq_right hhd]
    have ht : 1 ≤ (max a b / d) ^ 3 := one_le_pow₀ ((one_le_div hd).mpr hdab)
    rw [min_eq_left ht, mul_one]
    exact h1
  · rw [max_eq_left hhd.le]
    have hh : 0 < h := lt_trans hd hhd
    have hm := h2 hh
    have hmm : max a b * min a b = a * b := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab, min_eq_left hab]; ring
      · rw [max_eq_left hab, min_eq_right hab]
    have key : V * (min a b) ^ 3 * (max a b / h) ^ 3 = V * (a * b) ^ 3 / h ^ 3 := by
      rw [← hmm]; field_simp
    rcases le_total ((max a b / h) ^ 3) 1 with ht | ht
    · rw [min_eq_right ht, key]
      exact hm
    · rw [min_eq_left ht, mul_one]
      exact h1

/-- Pointwise: the envelope product is dominated by the shell sum. -/
lemma sdt_pair_pointwise (p q d : ℝ) (hp0 : 0 < p) (hq0 : 0 < q) (hd : 0 < d) (x y : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ j l : ℕ, x ≤ sdtG d j ∧ y ≤ sdtG d l ∧
      (max x d) ^ (-p) * (max y d) ^ (-q)
        ≤ ((2:ℝ) ^ p * (sdtG d j) ^ (-p)) * ((2:ℝ) ^ q * (sdtG d l) ^ (-q)) := by
  obtain ⟨j, hj1, hj2⟩ := sdt_shell_index p d x hp0.le hd hx
  obtain ⟨l, hl1, hl2⟩ := sdt_shell_index q d y hq0.le hd hy
  refine ⟨j, l, hj1, hl1, ?_⟩
  have h0 : 0 ≤ (max x d) ^ (-p) := Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _
  exact mul_le_mul hj2 hl2 (Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (sdtG_pos hd j).le _))

/-- `sdyE` is measurable in the position. -/
lemma sdt_sdyE_measurable (a d : ℝ) : Measurable (fun x : Pos => sdyE a d x) := by
  unfold sdyE
  exact (measurable_norm.max measurable_const).pow_const _

lemma sdt_sdyE_nonneg (a d : ℝ) (hd : 0 < d) (x : Pos) : 0 ≤ sdyE a d x :=
  Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _

/-- The power identity `a^{-p} a^3 = a^{3-p}`. -/
lemma sdt_rpow_three_sub (a p : ℝ) (ha : 0 < a) : a ^ (-p) * a ^ (3 : ℕ) = a ^ (3 - p) := by
  rw [← sdt_rpow_add_nat a (-p) ha]
  congr 1
  ring

/-- The abstract pair estimate (dyadic shells, Tonelli, triangle sums and the crux bound). -/
theorem sdt_abstract (p q : ℝ) (hp0 : 0 < p) (hp3 : p < 3) (hq0 : 0 < q) (hq3 : q < 3)
    (hpq : 3 < p + q) (V : ℝ) (hV : 0 ≤ V) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (X Y : Ω → Pos), Measurable X → Measurable Y → ∀ d h : ℝ, 0 < d → d ≤ 1 → 0 ≤ h → h ≤ 1 →
      (∀ a b : ℝ, 0 < a → 0 < b →
        ν {ω | ‖X ω‖ ≤ a ∧ ‖Y ω‖ ≤ b} ≤ ENNReal.ofReal (V * (min a b) ^ 3)) →
      (0 < h → ∀ a b : ℝ, 0 < a → 0 < b →
        ν {ω | ‖X ω‖ ≤ a ∧ ‖Y ω‖ ≤ b} ≤ ENNReal.ofReal (V * (a * b) ^ 3 / h ^ 3)) →
      Integrable (fun ω => sdyE p d (X ω) * sdyE q d (Y ω)) ν ∧
        ∫ ω, sdyE p d (X ω) * sdyE q d (Y ω) ∂ν ≤ C' * (d + h) ^ (-(p + q - 3)) := by
  -- exponents and constants
  set e : ℝ := 3 - p - q with he_def
  have he : e < 0 := by rw [he_def]; linarith
  have he3 : 0 < e + 3 := by rw [he_def]; linarith
  obtain ⟨Kc, hKc0, hKc⟩ := sdt_crux e he he3
  have hs1 : 0 < 3 - p := by linarith
  have hs2 : 0 < 3 - q := by linarith
  set c : ℝ := (2:ℝ) ^ p * (2:ℝ) ^ q * V with hc_def
  have hc0 : 0 ≤ c := by rw [hc_def]; exact mul_nonneg (by positivity) hV
  set Ks : ℝ := (1 - (2:ℝ) ^ (-(3 - p)))⁻¹ + 1 with hKs_def
  set Kq : ℝ := (1 - (2:ℝ) ^ (-(3 - q)))⁻¹ with hKq_def
  have hKs0 : 0 ≤ Ks := by
    have : (0:ℝ) ≤ (1 - (2:ℝ) ^ (-(3 - p)))⁻¹ := inv_nonneg.mpr (by
      have : (2:ℝ) ^ (-(3 - p)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith)
    rw [hKs_def]; linarith
  have hKq0 : 0 ≤ Kq := by
    have : (0:ℝ) ≤ (1 - (2:ℝ) ^ (-(3 - q)))⁻¹ := inv_nonneg.mpr (by
      have : (2:ℝ) ^ (-(3 - q)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith)
    rw [hKq_def]; exact this
  set C' : ℝ := (c * Ks + c * Kq) * Kc * (2:ℝ) ^ (-e) with hC'_def
  have hC'0 : 0 ≤ C' := by
    rw [hC'_def]
    have : 0 ≤ c * Ks + c * Kq := by positivity
    have : 0 ≤ (2:ℝ) ^ (-e) := by positivity
    positivity
  refine ⟨C', hC'0, ?_⟩
  intro Ω _ ν _ X Y hX hY d h hd hd1 hh0 hh1 hν1 hν2
  have hHpos : 0 < max h d := lt_of_lt_of_le hd (le_max_right _ _)
  have hdH : d ≤ max h d := le_max_right _ _
  have hH2 : d + h ≤ 2 * max h d := by
    have := le_max_left h d
    have := le_max_right h d
    linarith
  have hκ : ∀ x : ℝ, 0 ≤ x → 0 ≤ min 1 ((x / max h d) ^ 3) := fun x hx =>
    le_min zero_le_one (pow_nonneg (div_nonneg hx hHpos.le) 3)
  -- shell sets and weights
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℕ → Set Ω,
      ∀ j l, S j l = {ω | ‖X ω‖ ≤ sdtG d j ∧ ‖Y ω‖ ≤ sdtG d l} := ⟨_, fun _ _ => rfl⟩
  have hSm : ∀ j l, MeasurableSet (S j l) := by
    intro j l
    rw [hS]
    exact (measurableSet_le hX.norm measurable_const).inter (measurableSet_le hY.norm measurable_const)
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ → ℝ≥0∞, ∀ j l, w j l =
      ENNReal.ofReal ((2:ℝ) ^ p * (sdtG d j) ^ (-p)) * ENNReal.ofReal ((2:ℝ) ^ q * (sdtG d l) ^ (-q)) :=
    ⟨_, fun _ _ => rfl⟩
  -- pointwise domination by the shell sum
  have hpt : ∀ ω, ENNReal.ofReal (sdyE p d (X ω) * sdyE q d (Y ω))
      ≤ ∑' j, ∑' l, (S j l).indicator (fun _ => w j l) ω := by
    intro ω
    obtain ⟨j, l, hj, hl, hE⟩ := sdt_pair_pointwise p q d hp0 hq0 hd (‖X ω‖) (‖Y ω‖)
      (norm_nonneg _) (norm_nonneg _)
    have hmem : ω ∈ S j l := by rw [hS]; exact ⟨hj, hl⟩
    have hE' : sdyE p d (X ω) * sdyE q d (Y ω)
        ≤ ((2:ℝ) ^ p * (sdtG d j) ^ (-p)) * ((2:ℝ) ^ q * (sdtG d l) ^ (-q)) := hE
    have hA : 0 ≤ (2:ℝ) ^ p * (sdtG d j) ^ (-p) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (sdtG_pos hd j).le _)
    have hB : 0 ≤ (2:ℝ) ^ q * (sdtG d l) ^ (-q) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (sdtG_pos hd l).le _)
    calc ENNReal.ofReal (sdyE p d (X ω) * sdyE q d (Y ω))
        ≤ ENNReal.ofReal (((2:ℝ) ^ p * (sdtG d j) ^ (-p)) * ((2:ℝ) ^ q * (sdtG d l) ^ (-q))) :=
          ENNReal.ofReal_le_ofReal hE'
      _ = w j l := by rw [hw, ENNReal.ofReal_mul hA]
      _ = (S j l).indicator (fun _ => w j l) ω := by rw [Set.indicator_of_mem hmem]
      _ ≤ ∑' l', (S j l').indicator (fun _ => w j l') ω :=
          ENNReal.le_tsum (f := fun l' => (S j l').indicator (fun _ => w j l') ω) l
      _ ≤ ∑' j', ∑' l', (S j' l').indicator (fun _ => w j' l') ω :=
          ENNReal.le_tsum (f := fun j' => ∑' l', (S j' l').indicator (fun _ => w j' l') ω) j
  -- integrate the domination
  have hL1 : ∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω) * sdyE q d (Y ω)) ∂ν
      ≤ ∫⁻ ω, ∑' j, ∑' l, (S j l).indicator (fun _ => w j l) ω ∂ν := lintegral_mono hpt
  have hL2 : ∫⁻ ω, ∑' j, ∑' l, (S j l).indicator (fun _ => w j l) ω ∂ν
      = ∑' j, ∑' l, w j l * ν (S j l) := by
    rw [lintegral_tsum (fun j => (Measurable.tsum
      (fun l => measurable_const.indicator (hSm j l))).aemeasurable)]
    congr 1
    funext j
    rw [lintegral_tsum (fun l => (measurable_const.indicator (hSm j l)).aemeasurable)]
    congr 1
    funext l
    rw [lintegral_indicator_const (hSm j l)]
  -- the constants of the weights
  obtain ⟨Wf, hWf⟩ : ∃ Wf : ℕ → ℕ → ℝ, ∀ j l, Wf j l = c * (sdtG d j) ^ (-p) * (sdtG d l) ^ (-q)
      * (min (sdtG d j) (sdtG d l)) ^ (3 : ℕ) * min 1 ((max (sdtG d j) (sdtG d l) / max h d) ^ 3) :=
    ⟨_, fun _ _ => rfl⟩
  -- the shell-pair mass bound in the weighted form
  have hterm : ∀ j l, w j l * ν (S j l) ≤ ENNReal.ofReal (Wf j l) := by
    intro j l
    have ha : 0 < sdtG d j := sdtG_pos hd j
    have hb : 0 < sdtG d l := sdtG_pos hd l
    have hdab : d ≤ max (sdtG d j) (sdtG d l) := le_trans (sdtG_ge hd j) (le_max_left _ _)
    have hmass : ν (S j l) ≤ ENNReal.ofReal (V * (min (sdtG d j) (sdtG d l)) ^ 3
        * min 1 ((max (sdtG d j) (sdtG d l) / max h d) ^ 3)) := by
      rw [hS]
      exact sdt_mass_bound V h d (sdtG d j) (sdtG d l) hd ha hb hdab
        (hν1 _ _ ha hb) (fun hh => hν2 hh _ _ ha hb)
    have hA : 0 ≤ (2:ℝ) ^ p * (sdtG d j) ^ (-p) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg ha.le _)
    have hB : 0 ≤ (2:ℝ) ^ q * (sdtG d l) ^ (-q) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hb.le _)
    have hcomb : w j l * ENNReal.ofReal (V * (min (sdtG d j) (sdtG d l)) ^ 3
        * min 1 ((max (sdtG d j) (sdtG d l) / max h d) ^ 3)) = ENNReal.ofReal (Wf j l) := by
      rw [hw, hWf, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hB)]
      congr 1
      rw [hc_def]
      ring
    calc w j l * ν (S j l) ≤ w j l * ENNReal.ofReal (V * (min (sdtG d j) (sdtG d l)) ^ 3
        * min 1 ((max (sdtG d j) (sdtG d l) / max h d) ^ 3)) :=
          mul_le_mul_of_nonneg_left hmass (zero_le)
      _ = ENNReal.ofReal (Wf j l) := hcomb
  have hL3 : ∑' j, ∑' l, w j l * ν (S j l) ≤ ∑' j, ∑' l, ENNReal.ofReal (Wf j l) :=
    ENNReal.tsum_le_tsum (fun j => ENNReal.tsum_le_tsum (fun l => hterm j l))
  -- split the weights into the two triangles
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ → ℕ → ℝ≥0∞, ∀ j l, g1 j l =
      ENNReal.ofReal (c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3))
        * (if j ≤ l then ENNReal.ofReal ((sdtG d j) ^ (3 - p)) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℕ → ℕ → ℝ≥0∞, ∀ j l, g2 j l =
      ENNReal.ofReal (c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3))
        * (if l < j then ENNReal.ofReal ((sdtG d l) ^ (3 - q)) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  have hsplit : ∀ j l, ENNReal.ofReal (Wf j l) ≤ g1 j l + g2 j l := by
    intro j l
    have ha : 0 < sdtG d j := sdtG_pos hd j
    have hb : 0 < sdtG d l := sdtG_pos hd l
    by_cases hjl : j ≤ l
    · have hg2z : g2 j l = 0 := by
        rw [hg2, if_neg (not_lt.mpr hjl), mul_zero]
      rw [hg2z, add_zero, hg1, if_pos hjl]
      have hWe : Wf j l = c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3)
          * (sdtG d j) ^ (3 - p) := by
        rw [hWf, min_eq_left (sdtG_mono hd hjl), max_eq_right (sdtG_mono hd hjl),
          ← sdt_rpow_three_sub (sdtG d j) p ha]
        ring
      have hnn : 0 ≤ c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3) :=
        mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg hb.le _)) (hκ _ hb.le)
      rw [← ENNReal.ofReal_mul hnn, hWe]
    · have hlt : l < j := not_le.mp hjl
      have hg1z : g1 j l = 0 := by
        rw [hg1, if_neg hjl, mul_zero]
      rw [hg1z, zero_add, hg2, if_pos hlt]
      have hWe : Wf j l = c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3)
          * (sdtG d l) ^ (3 - q) := by
        rw [hWf, min_eq_right (sdtG_mono hd hlt.le), max_eq_left (sdtG_mono hd hlt.le),
          ← sdt_rpow_three_sub (sdtG d l) q hb]
        ring
      have hnn : 0 ≤ c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3) :=
        mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg ha.le _)) (hκ _ ha.le)
      rw [← ENNReal.ofReal_mul hnn, hWe]
  -- the two triangle sums, closed by the crux bound
  have hcrux : ∑' l : ℕ, ENNReal.ofReal ((sdtG d l) ^ e * min 1 ((sdtG d l / max h d) ^ 3))
      ≤ ENNReal.ofReal (Kc * (max h d) ^ e) := hKc d (max h d) hd hdH
  have hcKs : 0 ≤ c * Ks := mul_nonneg hc0 hKs0
  have hcKq : 0 ≤ c * Kq := mul_nonneg hc0 hKq0
  have hg1l : ∀ l : ℕ, ∑' j, g1 j l ≤
      ENNReal.ofReal (c * Ks * ((sdtG d l) ^ e * min 1 ((sdtG d l / max h d) ^ 3))) := by
    intro l
    have hb : 0 < sdtG d l := sdtG_pos hd l
    have hnn : 0 ≤ c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3) :=
      mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg hb.le _)) (hκ _ hb.le)
    have htri := sdt_pow_tri_le (3 - p) hs1 d hd l
    have hbe : (sdtG d l) ^ e = (sdtG d l) ^ (3 - p) * (sdtG d l) ^ (-q) := by
      rw [← Real.rpow_add hb]; congr 1
    calc ∑' j, g1 j l = ∑' j, ENNReal.ofReal (c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3))
          * (if j ≤ l then ENNReal.ofReal ((sdtG d j) ^ (3 - p)) else 0) :=
          tsum_congr (fun j => hg1 j l)
      _ = ENNReal.ofReal (c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3))
          * ∑' j, (if j ≤ l then ENNReal.ofReal ((sdtG d j) ^ (3 - p)) else 0) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (c * (sdtG d l) ^ (-q) * min 1 ((sdtG d l / max h d) ^ 3))
          * ENNReal.ofReal (Ks * (sdtG d l) ^ (3 - p)) :=
          mul_le_mul_of_nonneg_left htri (zero_le)
      _ = ENNReal.ofReal (c * Ks * ((sdtG d l) ^ e * min 1 ((sdtG d l / max h d) ^ 3))) := by
          rw [← ENNReal.ofReal_mul hnn]
          congr 1
          rw [hbe]
          ring
  have hg1sum : ∑' j, ∑' l, g1 j l ≤ ENNReal.ofReal (c * Ks * Kc * (max h d) ^ e) := by
    rw [ENNReal.tsum_comm]
    calc ∑' l, ∑' j, g1 j l
        ≤ ∑' l, ENNReal.ofReal (c * Ks * ((sdtG d l) ^ e * min 1 ((sdtG d l / max h d) ^ 3))) :=
          ENNReal.tsum_le_tsum hg1l
      _ = ENNReal.ofReal (c * Ks) * ∑' l, ENNReal.ofReal ((sdtG d l) ^ e * min 1 ((sdtG d l / max h d) ^ 3)) := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro l
          rw [ENNReal.ofReal_mul hcKs]
      _ ≤ ENNReal.ofReal (c * Ks) * ENNReal.ofReal (Kc * (max h d) ^ e) :=
          mul_le_mul_of_nonneg_left hcrux (zero_le)
      _ = ENNReal.ofReal (c * Ks * Kc * (max h d) ^ e) := by
          rw [← ENNReal.ofReal_mul hcKs]
          congr 1
          ring
  have hg2j : ∀ j : ℕ, ∑' l, g2 j l ≤
      ENNReal.ofReal (c * Kq * ((sdtG d j) ^ e * min 1 ((sdtG d j / max h d) ^ 3))) := by
    intro j
    have ha : 0 < sdtG d j := sdtG_pos hd j
    have hnn : 0 ≤ c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3) :=
      mul_nonneg (mul_nonneg hc0 (Real.rpow_nonneg ha.le _)) (hκ _ ha.le)
    have htri := sdt_pow_tri_lt (3 - q) hs2 d hd j
    have hae : (sdtG d j) ^ e = (sdtG d j) ^ (3 - q) * (sdtG d j) ^ (-p) := by
      rw [← Real.rpow_add ha]; congr 1; rw [he_def]; ring
    calc ∑' l, g2 j l = ∑' l, ENNReal.ofReal (c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3))
          * (if l < j then ENNReal.ofReal ((sdtG d l) ^ (3 - q)) else 0) :=
          tsum_congr (fun l => hg2 j l)
      _ = ENNReal.ofReal (c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3))
          * ∑' l, (if l < j then ENNReal.ofReal ((sdtG d l) ^ (3 - q)) else 0) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (c * (sdtG d j) ^ (-p) * min 1 ((sdtG d j / max h d) ^ 3))
          * ENNReal.ofReal (Kq * (sdtG d j) ^ (3 - q)) :=
          mul_le_mul_of_nonneg_left htri (zero_le)
      _ = ENNReal.ofReal (c * Kq * ((sdtG d j) ^ e * min 1 ((sdtG d j / max h d) ^ 3))) := by
          rw [← ENNReal.ofReal_mul hnn]
          congr 1
          rw [hae]
          ring
  have hg2sum : ∑' j, ∑' l, g2 j l ≤ ENNReal.ofReal (c * Kq * Kc * (max h d) ^ e) := by
    calc ∑' j, ∑' l, g2 j l
        ≤ ∑' j, ENNReal.ofReal (c * Kq * ((sdtG d j) ^ e * min 1 ((sdtG d j / max h d) ^ 3))) :=
          ENNReal.tsum_le_tsum hg2j
      _ = ENNReal.ofReal (c * Kq) * ∑' j, ENNReal.ofReal ((sdtG d j) ^ e * min 1 ((sdtG d j / max h d) ^ 3)) := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro j
          rw [ENNReal.ofReal_mul hcKq]
      _ ≤ ENNReal.ofReal (c * Kq) * ENNReal.ofReal (Kc * (max h d) ^ e) :=
          mul_le_mul_of_nonneg_left hcrux (zero_le)
      _ = ENNReal.ofReal (c * Kq * Kc * (max h d) ^ e) := by
          rw [← ENNReal.ofReal_mul hcKq]
          congr 1
          ring
  have hsplit_sum : ∑' j, ∑' l, (g1 j l + g2 j l) = ∑' j, ∑' l, g1 j l + ∑' j, ∑' l, g2 j l := by
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    exact ENNReal.tsum_add
  -- the total bound, uniform in the data
  have hTotal : ∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω) * sdyE q d (Y ω)) ∂ν
      ≤ ENNReal.ofReal (C' * (d + h) ^ e) := by
    have hHe : (max h d) ^ e ≤ (2:ℝ) ^ (-e) * (d + h) ^ e :=
      sdt_rpow_le_of_le_two_mul e (max h d) (d + h) he.le hHpos (by linarith) hH2
    have hnn1 : 0 ≤ c * Ks * Kc * (max h d) ^ e :=
      mul_nonneg (mul_nonneg (mul_nonneg hc0 hKs0) hKc0) (Real.rpow_nonneg hHpos.le _)
    have hnn2 : 0 ≤ c * Kq * Kc * (max h d) ^ e :=
      mul_nonneg (mul_nonneg (mul_nonneg hc0 hKq0) hKc0) (Real.rpow_nonneg hHpos.le _)
    have hKK : 0 ≤ (c * Ks + c * Kq) * Kc := mul_nonneg (add_nonneg hcKs hcKq) hKc0
    calc ∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω) * sdyE q d (Y ω)) ∂ν
        ≤ ∫⁻ ω, ∑' j, ∑' l, (S j l).indicator (fun _ => w j l) ω ∂ν := hL1
      _ = ∑' j, ∑' l, w j l * ν (S j l) := hL2
      _ ≤ ∑' j, ∑' l, ENNReal.ofReal (Wf j l) := hL3
      _ ≤ ∑' j, ∑' l, (g1 j l + g2 j l) :=
          ENNReal.tsum_le_tsum (fun j => ENNReal.tsum_le_tsum (fun l => hsplit j l))
      _ = ∑' j, ∑' l, g1 j l + ∑' j, ∑' l, g2 j l := hsplit_sum
      _ ≤ ENNReal.ofReal (c * Ks * Kc * (max h d) ^ e) + ENNReal.ofReal (c * Kq * Kc * (max h d) ^ e) :=
          add_le_add hg1sum hg2sum
      _ = ENNReal.ofReal ((c * Ks + c * Kq) * Kc * (max h d) ^ e) := by
          rw [← ENNReal.ofReal_add hnn1 hnn2]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (C' * (d + h) ^ e) := by
          apply ENNReal.ofReal_le_ofReal
          calc (c * Ks + c * Kq) * Kc * (max h d) ^ e
              ≤ (c * Ks + c * Kq) * Kc * ((2:ℝ) ^ (-e) * (d + h) ^ e) :=
                mul_le_mul_of_nonneg_left hHe hKK
            _ = C' * (d + h) ^ e := by rw [hC'_def]; ring
  -- conversion to the Bochner integral
  have hexp : -(p + q - 3) = e := by rw [he_def]; ring
  rw [hexp]
  have hnonneg : 0 ≤ᵐ[ν] (fun ω => sdyE p d (X ω) * sdyE q d (Y ω)) :=
    Filter.Eventually.of_forall (fun ω =>
      mul_nonneg (sdt_sdyE_nonneg p d hd (X ω)) (sdt_sdyE_nonneg q d hd (Y ω)))
  have hmeas : Measurable (fun ω => sdyE p d (X ω) * sdyE q d (Y ω)) :=
    ((sdt_sdyE_measurable p d).comp hX).mul ((sdt_sdyE_measurable q d).comp hY)
  have hfin : ∫⁻ ω, ENNReal.ofReal (sdyE p d (X ω) * sdyE q d (Y ω)) ∂ν < ⊤ :=
    lt_of_le_of_lt hTotal ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC'0 (Real.rpow_nonneg (by linarith) _)) hTotal

end RieszChaos.ProofsB
