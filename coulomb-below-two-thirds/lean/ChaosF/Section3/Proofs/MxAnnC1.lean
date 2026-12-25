module

public import ChaosF.Section3.Proofs.MxAnnD
public import ChaosF.Section3.Proofs.MxInt
public import ChaosF.Section3.Proofs.MxPermA
public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxCnt
public import ChaosF.Section3.Proofs.MxG1B

/-! # Part F, Section 3: the annular term, real-variable and integrability helpers (prefix `mxq_`)

* `mxq_wid_cmp`: the width at `U` against the width at `p ∈ [U, 2U)`;
* `mxq_pw_lb`: `width(max(Wr, |v|)) ≤ mx_pw(v)` (lower bound of the speed weight);
* `mxq_levels`, `mxq_levcount`: dyadic levels `2^n Wr ≤ p < 2^(n+1) Wr` and their number;
* `mxq_ql_int`: integrability of the level summand `mxn_ql` (as `mxd_int` for `qa`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

lemma mxq_minle {a b : ℝ} (hb : b ≤ 3 * a) (ha : 0 ≤ a) : min 1 b ≤ 3 * min 1 a := by
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 b]
  · rw [min_eq_right h]; exact (min_le_right _ _).trans hb

lemma mxq_min2 {hh X : ℝ} (hh0 : 0 ≤ hh) : min hh (2 * X) ≤ 2 * min hh X := by
  rcases min_cases hh X with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The width at a scale `U` against the width at `p ∈ [U, 2U)`. -/
lemma mxq_wid_cmp {hh A0 bb U p : ℝ} (hh0 : 0 ≤ hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hU : 0 < U)
    (h1 : U ≤ p) (h2 : p < 2 * U) :
    min hh (A0 + bb / min 1 (U ^ ((3 : ℝ) / 2))) ≤ 3 * min hh (A0 + bb / min 1 (p ^ ((3 : ℝ) / 2))) := by
  have hp : 0 < p := lt_of_lt_of_le hU h1
  have hm1 : 0 < min 1 (U ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
  have hm2 : 0 < min 1 (p ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hp _)
  have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
    have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
  have hpU : p ^ ((3 : ℝ) / 2) ≤ 3 * U ^ ((3 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow hp.le h2.le (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)
    rw [Real.mul_rpow (by norm_num) hU.le] at h
    nlinarith [Real.rpow_nonneg hU.le ((3 : ℝ) / 2)]
  have hmm : min 1 (p ^ ((3 : ℝ) / 2)) ≤ 3 * min 1 (U ^ ((3 : ℝ) / 2)) :=
    mxq_minle hpU (Real.rpow_nonneg hU.le _)
  have hYZ : bb / min 1 (U ^ ((3 : ℝ) / 2)) ≤ 3 * (bb / min 1 (p ^ ((3 : ℝ) / 2))) := by
    calc bb / min 1 (U ^ ((3 : ℝ) / 2)) = 3 * (bb / (3 * min 1 (U ^ ((3 : ℝ) / 2)))) := by
          field_simp
      _ ≤ 3 * (bb / min 1 (p ^ ((3 : ℝ) / 2))) := by
          gcongr
  rcases min_cases hh (A0 + bb / min 1 (p ^ ((3 : ℝ) / 2))) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The widths at `Wr` (the smallest scale) is at least `hh`. -/
lemma mxq_wid_Wr {hh A0 bb W Wr : ℝ} (hh0 : 0 < hh) (hWr : 0 < Wr) (hWW : Wr ≤ W) (hA : 0 ≤ A0)
    (hb : 0 < bb) (h1 : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb) (hW : 0 < W) :
    hh ≤ min hh (A0 + bb / min 1 (Wr ^ ((3 : ℝ) / 2))) := by
  have hm : 0 < min 1 (Wr ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hWr _)
  have hle : min 1 (Wr ^ ((3 : ℝ) / 2)) ≤ W ^ ((3 : ℝ) / 2) :=
    (min_le_right _ _).trans (Real.rpow_le_rpow hWr.le hWW (by norm_num))
  have hbW : 100 * hh ≤ bb / W ^ ((3 : ℝ) / 2) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hW _)]; linarith
  have hdiv : bb / W ^ ((3 : ℝ) / 2) ≤ bb / min 1 (Wr ^ ((3 : ℝ) / 2)) :=
    div_le_div_of_nonneg_left hb.le hm hle
  refine le_min le_rfl ?_
  nlinarith

/-- Pointwise facts for `s > 4W`: `r = (1+s²)/(W²+s²)` satisfies `16/17 ≤ r` and `16/17 ≤ r s²`. -/
lemma mxq_r_facts {s W : ℝ} (hs0 : 0 < s) (hs4 : 16 * W ^ 2 ≤ s ^ 2) :
    (16 / 17 : ℝ) ≤ (1 + s ^ 2) / (W ^ 2 + s ^ 2) ∧
      (16 / 17 : ℝ) ≤ (1 + s ^ 2) / (W ^ 2 + s ^ 2) * s ^ 2 := by
  have hT : 0 < W ^ 2 + s ^ 2 := by nlinarith [sq_nonneg W]
  set r := (1 + s ^ 2) / (W ^ 2 + s ^ 2) with hrdef
  have hr : r * (W ^ 2 + s ^ 2) = 1 + s ^ 2 := div_mul_cancel₀ _ hT.ne'
  have hr0 : 0 ≤ r := by positivity
  have h17 : r * (16 * (W ^ 2 + s ^ 2)) ≤ r * (17 * s ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hr0
  have hA : 16 * (1 + s ^ 2) ≤ r * (17 * s ^ 2) := by nlinarith
  constructor
  · by_contra hc
    rw [not_le] at hc
    have : r * (17 * s ^ 2) < (16 / 17) * (17 * s ^ 2) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      · linarith
    nlinarith
  · nlinarith

/-- For `s ≥ 4W`, the product `(r^{3/4}) min(1,s^{3/2})` is at least `1/2`. -/
lemma mxq_big {s W : ℝ} (hW : 0 < W) (hs : 4 * W ≤ s) :
    1 ≤ 2 * (((1 + s ^ 2) / (W ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 4)) * min 1 (s ^ ((3 : ℝ) / 2)) := by
  have hs0 : 0 < s := by linarith
  have hs4 : 16 * W ^ 2 ≤ s ^ 2 := by nlinarith
  obtain ⟨hr1, hr2⟩ := mxq_r_facts hs0 hs4
  have hT : 0 < W ^ 2 + s ^ 2 := by nlinarith [sq_nonneg W]
  have hr0 : 0 < (1 + s ^ 2) / (W ^ 2 + s ^ 2) := by positivity
  set r := (1 + s ^ 2) / (W ^ 2 + s ^ 2) with hrdef
  set q := r ^ ((3 : ℝ) / 4) with hqdef
  have hq0 : 0 ≤ q := Real.rpow_nonneg hr0.le _
  have hq4 : q ^ 4 = r ^ 3 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
      show (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hm0 : 0 < min 1 (s ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hs0 _)
  have hqa4 : (16 / 17 : ℝ) ^ 3 ≤ (q * min 1 (s ^ ((3 : ℝ) / 2))) ^ 4 := by
    rw [mul_pow, hq4]
    rcases le_total 1 s with h1 | h1
    · rw [min_eq_left (Real.one_le_rpow h1 (by norm_num))]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16 / 17) hr1 3
      simpa using this
    · rw [min_eq_right (Real.rpow_le_one hs0.le h1 (by norm_num))]
      have h6 : (s ^ ((3 : ℝ) / 2)) ^ 4 = s ^ 6 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
          show (3 : ℝ) / 2 * ((4 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h6]
      have : r ^ 3 * s ^ 6 = (r * s ^ 2) ^ 3 := by ring
      rw [this]
      exact pow_le_pow_left₀ (by norm_num) hr2 3
  have hqa : (1 / 2 : ℝ) ≤ q * min 1 (s ^ ((3 : ℝ) / 2)) := by
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 ≤ q * min 1 (s ^ ((3 : ℝ) / 2)) := mul_nonneg hq0 hm0.le
    have := pow_lt_pow_left₀ hc hpos (by norm_num : (4 : ℕ) ≠ 0)
    norm_num at this hqa4
    linarith
  linarith

/-- The speed weight is at least the width at the larger of `Wr` and `|v|`. -/
lemma mxq_pw_lb {hh A0 bb W Wr : ℝ} (v : Pos) (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb)
    (hW : 0 < W) (hW1 : W ≤ 1) (hWr : 0 < Wr) (hWrW : Wr ≤ W)
    (h1 : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb) :
    min hh (A0 + bb / min 1 ((max Wr ‖v‖) ^ ((3 : ℝ) / 2))) ≤ mx_pw hh A0 bb W v := by
  rcases le_total ‖v‖ (4 * W) with hs | hs
  · have h2 := mx_pw_ge_two hh A0 bb W v hh0 hA hb hW hW1 h1 hs
    exact (min_le_left _ _).trans (by linarith)
  · rw [max_eq_right (le_trans hWrW (by linarith [norm_nonneg v]))]
    set s := ‖v‖ with hsdef
    have hs0 : 0 < s := by linarith
    set X := A0 + bb * ((1 + s ^ 2) / (W ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 4) with hXdef
    have hr0 : 0 < (1 + s ^ 2) / (W ^ 2 + s ^ 2) := by
      have : 0 < W ^ 2 + s ^ 2 := by nlinarith [sq_nonneg W]
      positivity
    have hX : 0 < X := by
      have := Real.rpow_pos_of_pos hr0 ((3 : ℝ) / 4)
      rw [hXdef]; nlinarith
    have hpw : 2 * min hh X ≤ mx_pw hh A0 bb W v := by
      rw [mx_pw_form hh A0 bb W hA hb hW hh0 v]
      exact mx_pw_lower_min hh0 hX
    have hm := mxq_big hW hs
    have hm0 : 0 < min 1 (s ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hs0 _)
    have hbm : bb / min 1 (s ^ ((3 : ℝ) / 2)) ≤ 2 * (bb * ((1 + s ^ 2) / (W ^ 2 + s ^ 2)) ^ ((3 : ℝ) / 4)) := by
      rw [div_le_iff₀ hm0]
      have := mul_le_mul_of_nonneg_left hm hb.le
      nlinarith
    have hkey : A0 + bb / min 1 (s ^ ((3 : ℝ) / 2)) ≤ 2 * X := by
      rw [hXdef]; linarith
    calc min hh (A0 + bb / min 1 (s ^ ((3 : ℝ) / 2))) ≤ min hh (2 * X) := min_le_min_left _ hkey
      _ ≤ 2 * min hh X := mxq_min2 hh0.le
      _ ≤ mx_pw hh A0 bb W v := hpw

/-- Dyadic levels: `2^n Wr ≤ p < 2^(n+1) Wr` for `p ≥ Wr`. -/
lemma mxq_levels {p Wr : ℝ} (hWr : 0 < Wr) (hp : Wr ≤ p) :
    ∃ n : ℕ, (2 : ℝ) ^ n * Wr ≤ p ∧ p < (2 : ℝ) ^ (n + 1) * Wr := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (x := p / Wr) (y := (2 : ℝ))
    ((one_le_div hWr).2 hp) (by norm_num)
  refine ⟨n, (le_div_iff₀ hWr).1 h1, (div_lt_iff₀ hWr).1 h2⟩

/-- The number of dyadic levels below `N^4` is `≲ logScale N`. -/
lemma mxq_levcount {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (h : (2 : ℝ) ^ n * sc eWr N ≤ (N : ℝ) ^ 4) :
    (n : ℝ) ≤ (4 - eWr) / Real.log 2 * logScale N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsc : sc eWr N = (N : ℝ) ^ eWr := rfl
  have h2 : (2 : ℝ) ^ n ≤ (N : ℝ) ^ (4 - eWr) := by
    rw [Real.rpow_sub hN0, show (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ (4 : ℕ) by
      rw [← Real.rpow_natCast]; norm_num, ← hsc, le_div_iff₀ (mx_sc_pos _ N hN0)]
    exact h
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_rpow hN0] at hlog
  have hlogN : Real.log N ≤ logScale N := by
    unfold logScale; exact Real.log_le_log hN0 (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 4 - eWr := by unfold eWr eta; norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  nlinarith [mul_le_mul_of_nonneg_left hlogN hpos.le]

/-- Integrability of the level integrand `Sm(mxn_ql)` on `[0,t]` (as `mxd_int` for `qa`). -/
lemma mxq_ql_int {ζ : ℝ → ℝ} {T pad Cf cf : ℝ} {m₀ m₁ : ℕ} {K CR CE C₀ : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {x : mx_Par N} (hx : mx_Hyp ζ T pad Cf cf m₀ m₁ K CR CE C₀ f x) (hpad : x.D.tf < pad) (U : ℝ) :
    IntervalIntegrable (fun u => x.Sm (mxn_ql x U) u) volume 0 x.t := by
  have hD := hx.ready.physical
  have htf : x.t ≤ x.D.tf := hx.pref.1.2.2.1
  have hSub : Icc 0 x.t ⊆ Icc 0 x.D.tf := Icc_subset_Icc le_rfl htf
  have ht0 : 0 ≤ x.t := hx.tpos.le
  have hV : ∀ j, ContinuousOn (fun u => x.V j u) (Icc 0 x.t) := fun j =>
    (mxi_Vc x.D hD hpad j).mono hSub
  have hXb1 : ∀ j, ContinuousOn (fun u => x.Xb j u) (Icc 0 x.t) := fun j =>
    ((mxi_bar1_c x.D hD hpad j).comp (continuous_id.max continuous_const).continuousOn
      (fun u (hu : u ∈ Icc 0 x.D.tf) => ⟨le_max_right _ _, max_le hu.2 hD.range.1⟩)).mono hSub
  have hg1 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).1) (Icc 0 x.t) := fun i =>
    (mxi_g1_c x.D hD i).mono hSub
  have hg2 : ∀ i, ContinuousOn (fun u => (x.D.γ u i).2) (Icc 0 x.t) := fun i =>
    (mxi_g2_c x.D hD i).mono hSub
  have hvr : ∀ i j, ContinuousOn (fun u => ‖x.vr u i j‖) (Icc 0 x.t) := fun i j =>
    ((hg2 i).sub (hV j)).norm
  have hxr : ∀ i j, ContinuousOn (fun u => ‖(x.D.γ u i).1 - x.Xb j u‖) (Icc 0 x.t) := fun i j =>
    ((hg1 i).sub (hXb1 j)).norm
  have hQ : ∀ i j, MeasurableSet ({u | ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧
      U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U} ∩ Icc 0 x.t) := fun i j =>
    mxi_and (mxi_le (hxr i j) (continuousOn_const (c := 96 * mx_width N x.κ U)))
      (mxi_and (mxi_le (continuousOn_const (c := U / 2)) (hvr i j))
        (mxi_le (hvr i j) (continuousOn_const (c := 2 * U))))
  have hj : ∀ j ∈ x.J, IntervalIntegrable (fun u => ∑ i ∈ x.B u, mxn_ql x U u i j) volume 0 x.t := by
    intro j _
    have hrw : (fun u => ∑ i ∈ x.B u, mxn_ql x U u i j) =
        fun u => ∑ i ∈ x.A, (if x.H.entry x.D i ≤ u then mxn_ql x U u i j else 0) := by
      funext u
      unfold mx_Par.B Sparse.members
      rw [Finset.sum_filter]
    rw [hrw]
    convert IntervalIntegrable.sum x.A (fun i _ => mxi_t1 (e := x.H.entry x.D i)
      (G := fun _ => x.s2 / (2 * mx_width N x.κ U)) (Q := fun u =>
        ‖(x.D.γ u i).1 - x.Xb j u‖ ≤ 96 * mx_width N x.κ U ∧
          U / 2 ≤ ‖x.vr u i j‖ ∧ ‖x.vr u i j‖ ≤ 2 * U) ht0 continuousOn_const (hQ i j)) using 1
    funext u
    simp [Finset.sum_apply, mxn_ql]
  have hsm : (fun u => x.Sm (mxn_ql x U) u) = fun u => ∑ j ∈ x.J, ∑ i ∈ x.B u, mxn_ql x U u i j := by
    funext u
    unfold mx_Par.Sm
    exact Finset.sum_comm
  rw [hsm]
  convert IntervalIntegrable.sum x.J (fun j hj' => hj j hj') using 1
  funext u
  simp [Finset.sum_apply]

end ChaosF.Proofs
