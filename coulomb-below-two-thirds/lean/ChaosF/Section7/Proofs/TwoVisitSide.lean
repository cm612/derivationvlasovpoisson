module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.TwoVisitFlow
public import ChaosF.Section7.Proofs.TwoVisitOccupation

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set RepulsiveChaos
open scoped ENNReal

variable {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}

/-- Time is measured from the common endpoint, with the signs pointing
into the two respective intervals. Clamping makes this map global. -/
def visitClock (b k h x : ℝ) : ℝ := b + k * max 0 (min h x)

theorem visitClock_continuous (b k h : ℝ) : Continuous (visitClock b k h) := by
  unfold visitClock
  fun_prop

theorem visitClock_eq (b k h : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) h) :
    visitClock b k h x = b+k*x := by
  rw [visitClock, min_eq_right hx.2, max_eq_right hx.1]

theorem visitClock_mem (h x : ℝ) (hh : 0 ≤ h) :
    max 0 (min h x) ∈ Icc (0:ℝ) h :=
  ⟨le_max_left _ _, max_le hh (min_le_left _ _)⟩

private theorem visit_clock_gap {b k h h' x y : ℝ} (hk : k = 1 ∨ k = -1)
    (hx : x ∈ Icc (0:ℝ) h) (hy : y ∈ Icc (0:ℝ) h') :
    |visitClock b (-k) h' y - visitClock b k h x| = x+y := by
  rw [visitClock_eq b k h hx, visitClock_eq b (-k) h' hy]
  rcases hk with rfl | rfl
  · rw [show b + -1*y - (b+1*x) = -(x+y) by ring, abs_neg,
      abs_of_nonneg (add_nonneg hx.1 hy.1)]
  · rw [show b + -(-1)*y - (b+-1*x) = x+y by ring,
      abs_of_nonneg (add_nonneg hx.1 hy.1)]

private theorem visit_clock_displacement {b k h x y : ℝ} (hk : k = 1 ∨ k = -1)
    (hx : x ∈ Icc (0:ℝ) h) (hy : y ∈ Icc (0:ℝ) h) :
    |visitClock b k h x - visitClock b k h y| = |x-y| := by
  rw [visitClock_eq b k h hx, visitClock_eq b k h hy]
  rw [show b+k*x-(b+k*y)=k*(x-y) by ring, abs_mul]
  rcases hk with rfl | rfl <;> simp

theorem visit_bound_of_mass {a H : ℝ} {m : ℝ≥0∞}
    (ha : 0 < a) (hH : 0 ≤ H) (h : ENNReal.ofReal a*m ≤ ENNReal.ofReal H) :
    m ≤ ENNReal.ofReal (H/a) := by
  have he : ENNReal.ofReal a * ENNReal.ofReal (H/a) = ENNReal.ofReal H := by
    rw [← ENNReal.ofReal_mul ha.le, mul_comm, div_mul_cancel₀ _ ha.ne']
  rw [← he] at h
  exact (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal a ≠ 0)
    ENNReal.ofReal_ne_top).mp h

theorem visit_flow_continuous_on_clock (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (τ : ℝ → ℝ) (hc : Continuous τ)
    (hτ : ∀ x, τ x ∈ paddedWindow T pad) :
    Continuous (fun p : Phase × ℝ => φ (τ p.2) s p.1) := by
  apply continuousOn_univ.mp
  refine hφ.joint_continuous.comp (((hc.comp continuous_snd).prodMk
    (continuous_const.prodMk continuous_fst)).continuousOn) ?_
  intro p _
  exact ⟨hτ p.2, hs, mem_univ _⟩

/-- Both relative trajectory estimates hold on the entire common horizon;
the position estimate is then read only at clocks within one dwell time. -/
theorem visit_flow_occupation (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ) {s a b L r w : ℝ}
    (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad)
    (hL : b-a ≤ L) (hL0 : 0 ≤ L) (hw : 0 < w) (hr : r ≤ L*w)
    (hsmall : Cf*L^2 ≤ 1/4) (z z' : Phase) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hx₀ : ‖(φ t₀ s z).1-(φ t₀ s z').1‖ ≤ r)
    (hv₀ : ‖(φ t₀ s z).2-(φ t₀ s z').2‖ ≤ w) :
    (∀ t ∈ Icc a b, ‖(φ t s z).2-(φ t s z').2‖ ≤ 2*w) ∧
    (∀ t ∈ Icc a b, |t-t₀| ≤ r/w → ‖(φ t s z).1-(φ t s z').1‖ ≤ 3*r) := by
  have h := visit_flow_relative hf hφ hs hab ht₀ hL hL0 hw hr hsmall z z' hx₀ hv₀
  refine ⟨fun t ht => (h t ht).1, ?_⟩
  intro t ht hnear
  let x := (φ t s z).1-(φ t s z').1
  let x₀ := (φ t₀ s z).1-(φ t₀ s z').1
  have htri := norm_add_le (x-x₀) x₀
  rw [sub_add_cancel] at htri
  have hl := (le_div_iff₀ hw).mp hnear
  change ‖x‖ ≤ 3*r
  have hd : ‖x-x₀‖ ≤ (2*w)*|t-t₀| := (h t ht).2
  exact htri.trans (by change ‖x₀‖ ≤ r at hx₀; nlinarith)

/-- Fixed two-time tests for one orientation of the common endpoint.
Use both time occupations if there is room; otherwise force the exterior
visit at the common endpoint and retain its velocity bound. -/
theorem visit_one_side (hf : BaseData T pad Cf cf f)
    (hφ : ReferenceFlow T pad f φ)
    (hm : ∀ t ∈ paddedWindow T pad, ∀ u ∈ paddedWindow T pad,
      (markLaw f t).map (φ u t) = markLaw f u)
    {s a b L B k h h' : ℝ} (hs : s ∈ paddedWindow T pad)
    (hab : Icc a b ⊆ paddedWindow T pad) (hL : b-a ≤ L) (hL0 : 0 ≤ L)
    (hsmall : Cf*L^2 ≤ 1/4) (hk : k = 1 ∨ k = -1) (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hτ₁ : ∀ x ∈ Icc (0:ℝ) h, B+k*x ∈ Icc a b)
    (hτ₂ : ∀ x ∈ Icc (0:ℝ) h', B-k*x ∈ Icc a b)
    (z₁ z₂ : Phase) {v w y u : ℝ} (hv : 0 < v) (hy : 0 < y)
    (hw : 0 < w) (hu : 0 < u) (hvw : v ≤ h*w) (hvwL : v ≤ L*w) (hyuL : y ≤ L*u) :
    markLaw f s {z |
      (∃ x ∈ Icc (0:ℝ) h, ‖(φ (visitClock B k h x) s z).1-(φ (visitClock B k h x) s z₁).1‖ ≤ v ∧
        ‖(φ (visitClock B k h x) s z).2-(φ (visitClock B k h x) s z₁).2‖ ≤ w) ∧
      (∃ x ∈ Icc (0:ℝ) h', ‖(φ (visitClock B (-k) h' x) s z).1-(φ (visitClock B (-k) h' x) s z₂).1‖ ≤ y ∧
        ‖(φ (visitClock B (-k) h' x) s z).2-(φ (visitClock B (-k) h' x) s z₂).2‖ ≤ u)} ≤
      ENNReal.ofReal (243*(32768*Cf*spatialBallConstant^2) * (min y v)^2 * max y v * w^2 * u) := by
  classical
  let τ₁ := visitClock B k h
  let τ₂ := visitClock B (-k) h'
  have hτ₁' (x : ℝ) : τ₁ x ∈ Icc a b := hτ₁ _ (visitClock_mem h x hh)
  have hτ₂' (x : ℝ) : τ₂ x ∈ Icc a b := by
    simpa [τ₂, visitClock, sub_eq_add_neg, neg_mul] using hτ₂ _ (visitClock_mem h' x hh')
  have hk' : -k = 1 ∨ -k = -1 := by rcases hk with rfl | rfl <;> norm_num
  let B₀ : Set Phase := {z |
    (∃ x ∈ Icc (0:ℝ) h, ‖(φ (τ₁ x) s z).1-(φ (τ₁ x) s z₁).1‖ ≤ v ∧
      ‖(φ (τ₁ x) s z).2-(φ (τ₁ x) s z₁).2‖ ≤ w) ∧
    (∃ x ∈ Icc (0:ℝ) h', ‖(φ (τ₂ x) s z).1-(φ (τ₂ x) s z₂).1‖ ≤ y ∧
      ‖(φ (τ₂ x) s z).2-(φ (τ₂ x) s z₂).2‖ ≤ u)}
  change markLaw f s B₀ ≤ _
  have : IsProbabilityMeasure (markLaw f s) := (dns_markLaw_facts hf.toDensData s hs).1
  let A (ref : Phase) (W : ℝ) : Set (Phase × (ℝ × ℝ)) :=
    {p |
      ‖(φ (τ₁ p.2.1) s p.1).1-(φ (τ₁ p.2.1) s z₁).1‖ ≤ 3*v ∧
      ‖(φ (τ₂ p.2.2) s p.1).1-(φ (τ₂ p.2.2) s z₂).1‖ ≤ 3*y ∧
      ‖(φ (τ₁ p.2.1) s p.1).2-(φ (τ₁ p.2.1) s ref).2‖ ≤ W ∧
      ‖(φ (τ₂ p.2.2) s p.1).2-(φ (τ₂ p.2.2) s ref).2‖ ≤ W}
  have hA (ref : Phase) (W : ℝ) : MeasurableSet (A ref W) := by
    have hc₁ := visit_flow_continuous_on_clock hφ hs τ₁ (visitClock_continuous _ _ _) (fun x => hab (hτ₁' x))
    have hc₂ := visit_flow_continuous_on_clock hφ hs τ₂ (visitClock_continuous _ _ _) (fun x => hab (hτ₂' x))
    have hh₁ (z : Phase) : Continuous (fun p : Phase × (ℝ × ℝ) => φ (τ₁ p.2.1) s z) :=
      hc₁.comp (continuous_const.prodMk (continuous_fst.comp continuous_snd))
    have hh₂ (z : Phase) : Continuous (fun p : Phase × (ℝ × ℝ) => φ (τ₂ p.2.2) s z) :=
      hc₂.comp (continuous_const.prodMk (continuous_snd.comp continuous_snd))
    have hg₁ : Continuous (fun p : Phase × (ℝ × ℝ) => φ (τ₁ p.2.1) s p.1) :=
      hc₁.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hg₂ : Continuous (fun p : Phase × (ℝ × ℝ) => φ (τ₂ p.2.2) s p.1) :=
      hc₂.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (measurableSet_le ((hg₁.fst.sub (hh₁ z₁).fst).norm.measurable) measurable_const).inter
      ((measurableSet_le ((hg₂.fst.sub (hh₂ z₂).fst).norm.measurable) measurable_const).inter
      ((measurableSet_le ((hg₁.snd.sub (hh₁ ref).snd).norm.measurable) measurable_const).inter
      (measurableSet_le ((hg₂.snd.sub (hh₂ ref).snd).norm.measurable) measurable_const)))
  let m := min (3*v) (3*y)
  let R := max (3*v) (3*y)
  let D := 32768*Cf*spatialBallConstant^2
  let K := D*m^3*R^3
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  have hR0 : 0 < R := (show 0 < 3*v by positivity).trans_le (le_max_left _ _)
  have hD0 : 0 ≤ D := by dsimp [D]; have := hf.C_pos; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hker (ref : Phase) (W : ℝ) (hW : 0 < W) {x y' : ℝ}
      (hx : x ∈ Icc (0:ℝ) h) (hy' : y' ∈ Icc (0:ℝ) h') :
      markLaw f s ((fun z => (z,(x,y'))) ⁻¹' A ref W) ≤
        ENNReal.ofReal (K*(R/W+x+y')^(-3:ℝ)) := by
    have ht₁ := hab (hτ₁' x)
    have ht₂ := hab (hτ₂' y')
    have hδ : |τ₂ y'-τ₁ x| = x+y' := visit_clock_gap hk hx hy'
    have hl : |τ₂ y'-τ₁ x| ≤ L := by
      apply abs_le.mpr
      exact ⟨by linarith [(hτ₁' x).2, (hτ₂' y').1], by linarith [(hτ₁' x).1,(hτ₂' y').2]⟩
    have hs' : Cf*|τ₂ y'-τ₁ x|^2 ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl _) hf.C_pos.le).trans hsmall
    have he := visit_capped_kernel hf hφ hm hs ht₁ ht₂ hs'
      (φ (τ₁ x) s z₁).1 (φ (τ₂ y') s z₂).1 (φ (τ₁ x) s ref).2 (φ (τ₂ y') s ref).2
      (r := 3*v) (R := 3*y) (W := W) (by positivity) (by positivity) hW
    rw [hδ] at he
    simpa [A, K, D, m, R, add_assoc] using he
  have hδv : v/w ≤ h := (div_le_iff₀ hw).mpr hvw
  have hdv : 0 ≤ v/w := by positivity
  have hdy : 0 ≤ y/u := by positivity
  have hmdef : m = 3*min y v := by
    dsimp [m]
    rcases le_total v y with hvy | hyv
    · rw [min_eq_left (by linarith : 3*v ≤ 3*y), min_eq_right hvy]
    · rw [min_eq_right (by linarith : 3*y ≤ 3*v), min_eq_left hyv]
  have hRdef : R = 3*max y v := by
    dsimp [R]
    rcases le_total v y with hvy | hyv
    · rw [max_eq_right (by linarith : 3*v ≤ 3*y), max_eq_left hvy]
    · rw [max_eq_left (by linarith : 3*y ≤ 3*v), max_eq_right hyv]
  have hmn : 0 < min y v := lt_min hy hv
  have hMx : 0 < max y v := hy.trans_le (le_max_left _ _)
  have hprod : min y v * max y v = v*y := by
    rcases le_total y v with h | h <;> simp [min_eq_left h, min_eq_right h, max_eq_left h,
      max_eq_right h, mul_comm]
  by_cases hlong : y/u ≤ h'
  · have hocc : ∀ z ∈ B₀, ∃ U V : Set ℝ, U ⊆ Icc 0 h ∧ V ⊆ Icc 0 h' ∧
        ENNReal.ofReal (v/w) ≤ volume U ∧ ENNReal.ofReal (y/u) ≤ volume V ∧
        U ×ˢ V ⊆ (fun t => (z,t)) ⁻¹' A z₁ (2*w) := by
      intro z hz
      obtain ⟨⟨x,hx,hxv,hxw⟩,⟨x',hx',hxy,hxu⟩⟩ := hz
      have ho₁ := visit_flow_occupation hf hφ hs hab hL hL0 hw hvwL hsmall z z₁
        (hτ₁' x) hxv hxw
      have ho₂ := visit_flow_occupation hf hφ hs hab hL hL0 hu hyuL hsmall z z₂
        (hτ₂' x') hxy hxu
      refine ⟨Icc 0 h ∩ Icc (x-v/w) (x+v/w), Icc 0 h' ∩ Icc (x'-y/u) (x'+y/u),
        inter_subset_left, inter_subset_left,
        visit_window_volume _ _ _ _ hx hdv (by simpa using hδv),
        visit_window_volume _ _ _ _ hx' hdy (by simpa using hlong), ?_⟩
      intro q hq
      have hq₁ : q.1 ∈ Icc (0:ℝ) h ∩ Icc (x-v/w) (x+v/w) := hq.1
      have hq₂ : q.2 ∈ Icc (0:ℝ) h' ∩ Icc (x'-y/u) (x'+y/u) := hq.2
      have h1 : |τ₁ q.1-τ₁ x| ≤ v/w := by
        rw [visit_clock_displacement hk hq₁.1 hx]
        exact abs_le.mpr ⟨by linarith [hq₁.2.1], by linarith [hq₁.2.2]⟩
      have h2 : |τ₂ q.2-τ₂ x'| ≤ y/u := by
        rw [visit_clock_displacement hk' hq₂.1 hx']
        exact abs_le.mpr ⟨by linarith [hq₂.2.1], by linarith [hq₂.2.2]⟩
      exact ⟨ho₁.2 _ (hτ₁' q.1) h1, ho₂.2 _ (hτ₂' q.2) h2,
        ho₁.1 _ (hτ₁' q.1), ho₁.1 _ (hτ₂' q.2)⟩
    have hprod' := visit_rectangle_mass (markLaw f s) (Icc 0 h) (Icc 0 h')
      measurableSet_Icc measurableSet_Icc (A z₁ (2*w)) (hA z₁ (2*w)) B₀
      (ENNReal.ofReal (v/w)) (ENNReal.ofReal (y/u)) hocc
    have hI := visit_rectangle_weighted (R/(2*w)) K h h' (by positivity) hK0
      (fun x t => markLaw f s ((fun z => (z,(x,t))) ⁻¹' A z₁ (2*w)))
      (fun x hx t ht => hker z₁ (2*w) (by positivity) hx ht)
    rw [← ENNReal.ofReal_mul hdv] at hprod'
    have hmass := visit_bound_of_mass (show 0 < (v/w)*(y/u) by positivity)
      (show 0 ≤ K/(2*(R/(2*w))) by positivity) (hprod'.trans hI)
    refine hmass.trans_eq ?_
    congr 1
    have hrat : (min y v * max y v) / (v*y) = 1 := by
      rw [hprod, div_self (by positivity)]
    calc
      K / (2 * (R / (2*w))) / ((v/w)*(y/u)) =
          243 * D * (min y v)^2 * max y v * w^2 * u *
            ((min y v * max y v) / (v*y)) := by
        dsimp [K]
        rw [hmdef, hRdef]
        field_simp
        ring
      _ = _ := by rw [hrat, mul_one]
  · have hshort : h' ≤ y/u := le_of_not_ge hlong
    let U := min w u
    let zref := if w ≤ u then z₁ else z₂
    have hU : 0 < U := lt_min hw hu
    have hAc : MeasurableSet ((fun p : Phase × ℝ => (p.1,(p.2,0))) ⁻¹' A zref (2*U)) :=
      (hA _ _).preimage (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have ho : ∀ z ∈ B₀, ENNReal.ofReal (v/w) ≤
        (volume.restrict (Icc (0:ℝ) h)) ((fun x => (z,x)) ⁻¹'
          ((fun p : Phase × ℝ => (p.1,(p.2,0))) ⁻¹' A zref (2*U))) := by
      intro z hz
      obtain ⟨⟨x,hx,hxv,hxw⟩,⟨x',hx',hxy,hxu⟩⟩ := hz
      have ho₁ := visit_flow_occupation hf hφ hs hab hL hL0 hw hvwL hsmall z z₁
        (hτ₁' x) hxv hxw
      have ho₂ := visit_flow_occupation hf hφ hs hab hL hL0 hu hyuL hsmall z z₂
        (hτ₂' x') hxy hxu
      let J := Icc (0:ℝ) h ∩ Icc (x-v/w) (x+v/w)
      have hJ : J ⊆ Icc 0 h := inter_subset_left
      have hmass := visit_window_volume 0 h x (v/w) hx hdv (by simpa using hδv)
      have hsub : J ⊆ (fun x => (z,x)) ⁻¹'
          ((fun p : Phase × ℝ => (p.1,(p.2,0))) ⁻¹' A zref (2*U)) := by
        intro q hq
        have hq₁ : q ∈ Icc (0:ℝ) h := hq.1
        have h1 : |τ₁ q-τ₁ x| ≤ v/w := by
          rw [visit_clock_displacement hk hq₁ hx]
          exact abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
        have h2 : |τ₂ 0-τ₂ x'| ≤ y/u := by
          rw [visit_clock_displacement hk' ⟨le_rfl,hh'⟩ hx', zero_sub, abs_neg,
            abs_of_nonneg hx'.1]
          exact hx'.2.trans hshort
        refine ⟨ho₁.2 _ (hτ₁' q) h1, ho₂.2 _ (hτ₂' 0) h2, ?_, ?_⟩
        · by_cases hwu : w ≤ u
          · simpa [zref, U, hwu, min_eq_left hwu] using ho₁.1 _ (hτ₁' q)
          · simpa [zref, U, hwu, min_eq_right (le_of_not_ge hwu)] using ho₂.1 _ (hτ₁' q)
        · by_cases hwu : w ≤ u
          · simpa [zref, U, hwu, min_eq_left hwu] using ho₁.1 _ (hτ₂' 0)
          · simpa [zref, U, hwu, min_eq_right (le_of_not_ge hwu)] using ho₂.1 _ (hτ₂' 0)
      refine hmass.trans ?_
      calc
        volume J = (volume.restrict (Icc 0 h)) J := by
          rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr hJ]
        _ ≤ _ := measure_mono hsub
    have hmul := visit_occupation_mass (markLaw f s) (volume.restrict (Icc 0 h)) _ hAc B₀
      (ENNReal.ofReal (v/w)) ho
    have hI := visit_interval_weighted (R/(2*U)) K h (by positivity) hK0
      (fun x => markLaw f s ((fun z => (z,(x,0))) ⁻¹' A zref (2*U)))
      (fun x hx => by simpa using hker zref (2*U) (by positivity) hx (show (0:ℝ) ∈ Icc 0 h' from ⟨le_rfl,hh'⟩))
    have hmass := visit_bound_of_mass (show 0 < v/w by positivity)
      (show 0 ≤ K/(2*(R/(2*U))^2) by positivity) (hmul.trans hI)
    refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
    have hU2 : U^2 ≤ w*u := by
      rw [pow_two]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hU.le hw.le
    have hmV : min y v ≤ v := min_le_right _ _
    have hshort' :
      K / (2 * (R/(2*U))^2) / (v/w) =
        162 * D * (min y v)^2 * max y v * w * ((min y v)/v * U^2) := by
      dsimp [K]
      rw [hmdef, hRdef]
      field_simp
      ring
    rw [hshort']
    have hb' : min y v / v * U^2 ≤ w*u :=
      (mul_le_mul_of_nonneg_right ((div_le_one hv).mpr hmV) (sq_nonneg _)).trans (by simpa using hU2)
    have hb1 := mul_le_mul_of_nonneg_left hb'
      (show 0 ≤ 162*D*(min y v)^2*max y v*w by positivity)
    have hb2 : 0 ≤ D*(min y v)^2*max y v*w^2*u := by positivity
    nlinarith

end ChaosF.S7
