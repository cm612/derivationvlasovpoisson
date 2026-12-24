module

public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.VisitCountsDisc
public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: one-mark link bound (first step of `group_visit_mean`, L1554-1579)

`Linked` is the group edge: the probability over one mark that it is linked to a fixed mark is `O(N^{-1-2c})` for `c = 1/50`.
The three criteria are a box at time `t₀` (`sp_box`) and two meeting events (`meet_probability_proof`); all exponents are below `-1.04`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- `(N^x) (N^b)^l = N^(x + l b)`. -/
lemma gv_rpow_mul (N : ℕ) (hN : 0 < (N : ℝ)) (x b : ℝ) (l : ℕ) :
    (N : ℝ) ^ x * (sc b N) ^ l = (N : ℝ) ^ (x + (l : ℝ) * b) := by
  unfold sc
  rw [← Real.rpow_natCast ((N : ℝ) ^ b) l, ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1
  ring

/-- `(N^a)^k (N^b)^l = N^(k a + l b)`. -/
lemma gv_sc_pow_mul (N : ℕ) (hN : 0 < (N : ℝ)) (a b : ℝ) (k l : ℕ) :
    (sc a N) ^ k * (sc b N) ^ l = (N : ℝ) ^ ((k : ℝ) * a + (l : ℝ) * b) := by
  unfold sc
  rw [← Real.rpow_natCast ((N : ℝ) ^ a) k, ← Real.rpow_mul hN.le, ← Real.rpow_natCast ((N : ℝ) ^ b) l,
    ← Real.rpow_mul hN.le, ← Real.rpow_add hN]
  congr 1
  ring

/-- The two-sided exponent bound used in the three criteria: `N^x ≤ N^{-1-2c}` for `x ≤ -1-2c`, `N ≥ 1`. -/
lemma gv_pow_le (N : ℝ) (hN : 1 ≤ N) (x : ℝ) (hx : x ≤ -1 - 2 * (1 / 50 : ℝ)) :
    N ^ x ≤ N ^ (-1 - 2 * (1 / 50 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hN hx

/-- The exponent of the box criterion: `3(eH + eWr) + 3 eWr ≤ -1.04`. -/
lemma gv_exp_box : (3 : ℝ) * (eH + eWr) + 3 * eWr ≤ -1 - 2 * (1 / 50 : ℝ) := by
  unfold eH eWr eta; norm_num

/-- The exponent of the first meeting criterion: `eH + 2 ebs + 4 eUm ≤ -1.04`. -/
lemma gv_exp_meet1 : eH + 2 * ebs + 4 * eUm ≤ -1 - 2 * (1 / 50 : ℝ) := by
  unfold eH ebs eUm eU lStar eP eta; norm_num

/-- The exponent of the second meeting criterion: `eH + 2 eB(E_*) + 4 eU ≤ -1.04`. -/
lemma gv_exp_meet2 : eH + 2 * eB EStar + 4 * eU ≤ -1 - 2 * (1 / 50 : ℝ) := by
  unfold eH eB EStar eP eb eU eta; norm_num

/-- The first meeting radii satisfy `r ≤ V sc eH`, `V ≤ 1`. -/
lemma gv_meet1_side (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    sc eUm N ≤ 1 ∧ sc ebs N ≤ sc eUm N * sc eH N := by
  have hN0 : 0 < (N : ℝ) := by linarith
  constructor
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN (by unfold eUm eU lStar eP eta; norm_num)
  · have : sc eUm N * sc eH N = (N : ℝ) ^ (eUm + eH) := by
      unfold sc; rw [Real.rpow_add hN0]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hN (by unfold eUm eU lStar eP eH ebs eta; norm_num)

/-- The second meeting radii satisfy `r ≤ V sc eH`, `V ≤ 1`. -/
lemma gv_meet2_side (N : ℕ) (hN : 1 ≤ (N : ℝ)) :
    sc eU N ≤ 1 ∧ sc (eB EStar) N ≤ sc eU N * sc eH N := by
  have hN0 : 0 < (N : ℝ) := by linarith
  constructor
  · exact Real.rpow_le_one_of_one_le_of_nonpos hN (by unfold eU eta; norm_num)
  · have : sc eU N * sc eH N = (N : ℝ) ^ (eU + eH) := by
      unfold sc; rw [Real.rpow_add hN0]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hN (by unfold eU eH eB EStar eP eb eta; norm_num)

/-- **One-mark link bound**: for a fixed mark `z'`, the probability that a mark is linked to `z'` is `O(N^{-1-2c})`, `c = 1/50`, in either order. -/
theorem gv_linked_one (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ z' : Phase,
        markLaw f t₀ {z | Linked φ N t₀ z z'} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) := by
  obtain ⟨Cm, hCm, N₁, hN₁⟩ := meet_probability_proof T pad Cf cf
  set K0 : ℝ := (sp_C0 * (200 : ℝ) ^ 3) * (sp_C0 * (100 : ℝ) ^ 3) with hK0def
  have hK0 : 0 ≤ K0 :=
    mul_nonneg (mul_nonneg sp_C0_nonneg (by norm_num)) (mul_nonneg sp_C0_nonneg (by norm_num))
  have hKa : 0 ≤ |Cf| * K0 := mul_nonneg (abs_nonneg _) hK0
  refine ⟨|Cf| * K0 + 2 * Cm + 1, by linarith, max N₁ 2, ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht₀ z'
  have hT : 0 < T := hf.T_pos
  have hpad : 0 < pad := hf.pad_pos
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hNN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hwin : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hz0 : ∀ z : Phase, ref φ t₀ 0 z = z := fun z => vc_ref_zero T pad f φ hφ t₀ hwin z
  have hE0 : 0 ≤ (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := Real.rpow_nonneg hN0.le _
  -- the box criterion (positions and velocities at time `t₀`)
  set B : Set Phase := {z | ‖(ref φ t₀ 0 z).1 - (ref φ t₀ 0 z').1‖ ≤ 200 * sc (eH + eWr) N ∧
      ‖(ref φ t₀ 0 z).2 - (ref φ t₀ 0 z').2‖ ≤ 100 * sc eWr N} with hBdef
  have hB : markLaw f t₀ B ≤ ENNReal.ofReal (|Cf| * K0 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) := by
    have hv : t₀ + 0 ∈ Icc (-pad / 2) (T + pad / 2) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have h1 : 0 ≤ 200 * sc (eH + eWr) N := by unfold sc; positivity
    have h2 : 0 ≤ 100 * sc eWr N := by unfold sc; positivity
    have hs := sp_box T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ 0 hv z' (200 * sc (eH + eWr) N)
      (100 * sc eWr N) h1 h2
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (sc (eH + eWr) N) ^ 3 * (sc eWr N) ^ 3 = (N : ℝ) ^ ((3 : ℝ) * (eH + eWr) + (3 : ℝ) * eWr) := by
      have := gv_sc_pow_mul N hN0 (eH + eWr) eWr 3 3
      push_cast at this
      exact this
    have hY0 : 0 ≤ (N : ℝ) ^ ((3 : ℝ) * (eH + eWr) + (3 : ℝ) * eWr) := Real.rpow_nonneg hN0.le _
    have hP : Cf * ((sp_C0 * (200 * sc (eH + eWr) N) ^ 3) * (sp_C0 * (100 * sc eWr N) ^ 3))
        = Cf * K0 * ((sc (eH + eWr) N) ^ 3 * (sc eWr N) ^ 3) := by
      rw [hK0def]; ring
    rw [hP, hpow]
    calc Cf * K0 * (N : ℝ) ^ ((3 : ℝ) * (eH + eWr) + (3 : ℝ) * eWr)
        ≤ |Cf| * K0 * (N : ℝ) ^ ((3 : ℝ) * (eH + eWr) + (3 : ℝ) * eWr) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cf) hK0) hY0
      _ ≤ |Cf| * K0 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left (gv_pow_le _ hN1 _ gv_exp_box) hKa
  -- the first meeting criterion
  have hM1 : markLaw f t₀ {z | Meet φ N t₀ (sc ebs N) (sc eUm N) z z'} ≤
      ENNReal.ofReal (Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) := by
    obtain ⟨hV1, hrs⟩ := gv_meet1_side N hN1
    have hr : 0 < sc ebs N := Real.rpow_pos_of_pos hN0 _
    refine (hN₁ f hf φ hφ N hNN₁ t₀ ht₀ (sc ebs N) (sc eUm N) hr hV1 hrs z').trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hfac : sc eH N * (sc ebs N) ^ 2 * (sc eUm N) ^ 4 = (N : ℝ) ^ (eH + 2 * ebs + 4 * eUm) := by
      show (N : ℝ) ^ eH * (sc ebs N) ^ 2 * (sc eUm N) ^ 4 = _
      rw [gv_rpow_mul N hN0 eH ebs 2, gv_rpow_mul N hN0 (eH + ((2 : ℕ) : ℝ) * ebs) eUm 4]
      congr 1
    calc Cm * sc eH N * (sc ebs N) ^ 2 * (sc eUm N) ^ 4
        = Cm * (sc eH N * (sc ebs N) ^ 2 * (sc eUm N) ^ 4) := by ring
      _ = Cm * (N : ℝ) ^ (eH + 2 * ebs + 4 * eUm) := by rw [hfac]
      _ ≤ Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left (gv_pow_le _ hN1 _ gv_exp_meet1) hCm.le
  -- the second meeting criterion
  have hM2 : markLaw f t₀ {z | Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z'} ≤
      ENNReal.ofReal (Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) := by
    obtain ⟨hV1, hrs⟩ := gv_meet2_side N hN1
    have hr : 0 < sc (eB EStar) N := Real.rpow_pos_of_pos hN0 _
    refine (hN₁ f hf φ hφ N hNN₁ t₀ ht₀ (sc (eB EStar) N) (sc eU N) hr hV1 hrs z').trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hfac : sc eH N * (sc (eB EStar) N) ^ 2 * (sc eU N) ^ 4
        = (N : ℝ) ^ (eH + 2 * eB EStar + 4 * eU) := by
      show (N : ℝ) ^ eH * (sc (eB EStar) N) ^ 2 * (sc eU N) ^ 4 = _
      rw [gv_rpow_mul N hN0 eH (eB EStar) 2, gv_rpow_mul N hN0 (eH + ((2 : ℕ) : ℝ) * eB EStar) eU 4]
      congr 1
    calc Cm * sc eH N * (sc (eB EStar) N) ^ 2 * (sc eU N) ^ 4
        = Cm * (sc eH N * (sc (eB EStar) N) ^ 2 * (sc eU N) ^ 4) := by ring
      _ = Cm * (N : ℝ) ^ (eH + 2 * eB EStar + 4 * eU) := by rw [hfac]
      _ ≤ Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left (gv_pow_le _ hN1 _ gv_exp_meet2) hCm.le
  -- the three criteria cover the link
  have hsub : {z | Linked φ N t₀ z z'} ⊆
      B ∪ {z | Meet φ N t₀ (sc ebs N) (sc eUm N) z z'} ∪
        {z | Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z'} := by
    intro z hz
    have hz' : Linked φ N t₀ z z' := hz
    unfold Linked at hz'
    rcases hz' with ⟨h1, h2⟩ | h1 | h1
    · left
      left
      rw [hBdef]
      simp only [Set.mem_setOf_eq, hz0]
      exact ⟨h1, h2⟩
    · left
      right
      exact h1
    · right
      exact h1
  have hc0 : 0 ≤ |Cf| * K0 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := mul_nonneg hKa hE0
  have hc1 : 0 ≤ Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := mul_nonneg hCm.le hE0
  calc markLaw f t₀ {z | Linked φ N t₀ z z'}
      ≤ markLaw f t₀ (B ∪ {z | Meet φ N t₀ (sc ebs N) (sc eUm N) z z'} ∪
          {z | Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z'}) := measure_mono hsub
    _ ≤ markLaw f t₀ (B ∪ {z | Meet φ N t₀ (sc ebs N) (sc eUm N) z z'}) +
          markLaw f t₀ {z | Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z'} := measure_union_le _ _
    _ ≤ (markLaw f t₀ B + markLaw f t₀ {z | Meet φ N t₀ (sc ebs N) (sc eUm N) z z'}) +
          markLaw f t₀ {z | Meet φ N t₀ (sc (eB EStar) N) (sc eU N) z z'} :=
          add_le_add_left (measure_union_le _ _) _
    _ ≤ ENNReal.ofReal (|Cf| * K0 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) +
          ENNReal.ofReal (Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) +
          ENNReal.ofReal (Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) :=
          add_le_add (add_le_add hB hM1) hM2
    _ = ENNReal.ofReal (|Cf| * K0 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) +
          Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) + Cm * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) := by
          rw [ENNReal.ofReal_add (add_nonneg hc0 hc1) hc1, ENNReal.ofReal_add hc0 hc1]
    _ ≤ ENNReal.ofReal ((|Cf| * K0 + 2 * Cm + 1) * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (by nlinarith [hE0])

end ChaosF.Proofs

end
