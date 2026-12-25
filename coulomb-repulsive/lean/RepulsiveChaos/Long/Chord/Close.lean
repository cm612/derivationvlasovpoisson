module

public import RepulsiveChaos.Long.ChordLength
public import RepulsiveChaos.Long.Chord.Traversal

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Rank counting (L7, pointwise): among finitely many labels with values `v`, at most `m`
labels have fewer than `m` labels at or below their value. -/
theorem rank_small_count {ι : Type*} [DecidableEq ι] (Λ : Finset ι) (v : ι → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ((Λ.filter (fun l => ((Λ.filter (fun j => v j ≤ v l)).card : ℝ) < m)).card : ℝ) ≤ m := by
  set A := Λ.filter (fun l => ((Λ.filter (fun j => v j ≤ v l)).card : ℝ) < m) with hA
  rcases A.eq_empty_or_nonempty with hE | hne
  · rw [hE]; simpa using hm
  · obtain ⟨l, hl, hmax⟩ := A.exists_max_image v hne
    have hlA := (Finset.mem_filter.1 hl)
    have hsub : A ⊆ Λ.filter (fun j => v j ≤ v l) := by
      intro j hj
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, hmax j hj⟩
    have hcard : A.card ≤ (Λ.filter (fun j => v j ≤ v l)).card := Finset.card_le_card hsub
    have hc : ((A.card : ℕ) : ℝ) ≤ ((Λ.filter (fun j => v j ≤ v l)).card : ℝ) := by exact_mod_cast hcard
    linarith [hlA.2]

/-- The constant bookkeeping of L5: with `s = √(αη)`, `V = s R^{1-σ/2}`, `κ = c s² (R/2)^{1-σ}`. -/
theorem arc_constant (σ c s R : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hc : 0 < c) (hs : 0 < s) (hR : 0 < R) :
    8*R/(s*R^(1-σ/2)) + 2*(s*R^(1-σ/2))/(c*s^2*(R/2)^(1-σ)) ≤ (8+4/c)*R^(σ/2)/s := by
  set P := R^(σ/2) with hPdef
  set A := R^(1-σ/2) with hAdef
  set B := R^(1-σ) with hBdef
  set T := (2:ℝ)^(1-σ) with hTdef
  have hP : 0 < P := Real.rpow_pos_of_pos hR _
  have hA0 : 0 < A := Real.rpow_pos_of_pos hR _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hR _
  have hAB : A = B * P := by
    rw [hAdef, hBdef, hPdef, ← Real.rpow_add hR]; congr 1; ring
  have hRP : R = A * P := by
    rw [hAdef, hPdef, ← Real.rpow_add hR]
    have : (1-σ/2)+σ/2 = 1 := by ring
    rw [this, Real.rpow_one]
  have hdiv : (R/2)^(1-σ) = B / T := by
    rw [hBdef, hTdef, Real.div_rpow hR.le (by norm_num)]
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by linarith)
  have hT2 : T ≤ 2 := by
    calc T ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h1 : 8*R/(s*A) = 8*P/s := by
    rw [hRP]; field_simp
  have h2 : 2*(s*A)/(c*s^2*(B/T)) = 2*T*P/(c*s) := by
    rw [hAB]; field_simp
  rw [h1, hdiv, h2]
  have h3 : 2*T*P/(c*s) ≤ 4*P/(c*s) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h4 : (8+4/c)*P/s = 8*P/s + 4*P/(c*s) := by
    field_simp
  rw [h4]
  linarith

/-- L5 (arc bound, one dyadic scale): for one label with `u = r/g`, the time (in `y`) at which
`u ∈ (R/2,R]` while the rank is large is at most `(8+4/c) R^{σ/2}/√(αη)`. -/
theorem label_arc (σ c a0 η α R C : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hc : 0 < c)
    (ha0 : 0 < a0) (hη : 0 < η) (hα : 0 < α) (hR : 0 < R)
    (r g M N : ℝ → ℝ)
    (hr : ∀ y ∈ Icc (-1:ℝ) 1, 0 < r y)
    (hrd : ∀ y ∈ Icc (-1:ℝ) 1, HasDerivAt r (deriv r y) y ∧
      HasDerivAt (deriv r) (deriv (deriv r) y) y)
    (hg2 : ∀ y, HasDerivAt g (deriv g y) y ∧ HasDerivAt (deriv g) (deriv (deriv g) y) y)
    (hgv : ∀ y ∈ Icc (-1:ℝ) 1, 1 ≤ g y ∧ g y ≤ 2)
    (hgeq : ∀ y ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) y = C*a0*M y * g y)
    (hN : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ N y)
    (hsec : ∀ y ∈ Ioo (-1:ℝ) 1, deriv (deriv r) y ≥ c*a0*N y*(r y)^(1-σ) - C*a0*M y*r y)
    (hNm : MeasurableSet {y : ℝ | α*η ≤ a0 * N y}) :
    volume {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y} ≤
      ENNReal.ofReal ((8 + 4/c) * R^(σ/2) / √(α*η)) := by
  set u : ℝ → ℝ := fun y => r y / g y with hu
  set w : ℝ → ℝ := fun y => g y * deriv r y - deriv g y * r y with hw
  set w' : ℝ → ℝ := fun y => g y * deriv (deriv r) y - deriv (deriv g) y * r y with hw'
  set κ := c*(α*η)*(R/2)^(1-σ) with hκ
  set V := √(α*η) * R^(1-σ/2) with hV
  have hαη : 0 < α*η := mul_pos hα hη
  have hs : 0 < √(α*η) := Real.sqrt_pos.2 hαη
  have hsq : √(α*η)^2 = α*η := Real.sq_sqrt hαη.le
  have hg0 : ∀ y ∈ Icc (-1:ℝ) 1, g y ≠ 0 := fun y hy => by linarith [(hgv y hy).1]
  have hucont : ContinuousOn u (Icc (-1:ℝ) 1) := by
    intro y hy
    exact ((hrd y hy).1.continuousAt.div (hg2 y).1.continuousAt (hg0 y hy)).continuousWithinAt
  have hu' : ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt u (w y / g y ^ 2) y := by
    intro y hy
    have hyI : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hy
    have := (hrd y hyI).1.div (hg2 y).1 (hg0 y hyI)
    refine this.congr_deriv ?_
    simp only [hw]
    ring
  have hwcont : ContinuousOn w (Icc (-1:ℝ) 1) := by
    intro y hy
    have h1 : ContinuousAt (fun y => g y * deriv r y) y :=
      (hg2 y).1.continuousAt.mul (hrd y hy).2.continuousAt
    have h2 : ContinuousAt (fun y => deriv g y * r y) y :=
      (hg2 y).2.continuousAt.mul (hrd y hy).1.continuousAt
    exact (h1.sub h2).continuousWithinAt
  have hwd : ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt w (w' y) y := by
    intro y hy
    have hyI : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hy
    have A1 := (hg2 y).1.mul (hrd y hyI).2
    have A2 := (hg2 y).2.mul (hrd y hyI).1
    have := A1.sub A2
    refine this.congr_deriv ?_
    simp only [hw']
    ring
  have hw'eq : ∀ y ∈ Ioo (-1:ℝ) 1, w' y = g y * (deriv (deriv r) y + C*a0*M y * r y) := by
    intro y hy
    have hg'' : deriv (deriv g) y = -(C*a0*M y * g y) := by linarith [hgeq y hy]
    simp only [hw']
    rw [hg'']
    ring
  have hX : ∀ y ∈ Ioo (-1:ℝ) 1, c*a0*N y*(r y)^(1-σ) ≤ deriv (deriv r) y + C*a0*M y * r y := by
    intro y hy
    linarith [hsec y hy]
  have hXnn : ∀ y ∈ Ioo (-1:ℝ) 1, 0 ≤ deriv (deriv r) y + C*a0*M y * r y := by
    intro y hy
    have hyI : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hy
    have h0 : 0 ≤ c*a0*N y*(r y)^(1-σ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hc.le ha0.le) (hN y hyI))
        (Real.rpow_nonneg (hr y hyI).le _)
    linarith [hX y hy]
  have hnn : ∀ y ∈ Ioo (-1:ℝ) 1, 0 ≤ w' y := by
    intro y hy
    rw [hw'eq y hy]
    exact mul_nonneg (by linarith [(hgv y (Ioo_subset_Icc_self hy)).1]) (hXnn y hy)
  have hκw : ∀ y ∈ {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y},
      κ ≤ w' y := by
    rintro y ⟨hy, hu1, -, hN1⟩
    have hyI : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hy
    have hgy := hgv y hyI
    have hur : r y / g y ≤ r y := div_le_self (hr y hyI).le hgy.1
    have hrp : (R/2)^(1-σ) ≤ r y ^ (1-σ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hm : c*(α*η)*(R/2)^(1-σ) ≤ c*(a0*N y)*r y^(1-σ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hN1]) hc.le) hrp
        (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg hc.le (mul_nonneg ha0.le (hN y hyI)))
    have hlow : c*a0*N y*(r y)^(1-σ) ≤ w' y := by
      rw [hw'eq y hy]
      have := le_mul_of_one_le_left (hXnn y hy) hgy.1
      nlinarith [hX y hy]
    have : c*(α*η)*(R/2)^(1-σ) ≤ c*a0*N y*(r y)^(1-σ) := by
      have e : c*(a0*N y)*r y^(1-σ) = c*a0*N y*(r y)^(1-σ) := by ring
      linarith [hm, e]
    linarith
  have hκpos : 0 < κ := by
    rw [hκ]
    exact mul_pos (mul_pos hc hαη) (Real.rpow_pos_of_pos (by linarith) _)
  have hVpos : 0 < V := mul_pos hs (Real.rpow_pos_of_pos hR _)
  have hA1 : IsOpen (Ioo (-1:ℝ) 1 ∩ u ⁻¹' Ioi (R/2)) :=
    (hucont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hA2 : IsOpen (Ioo (-1:ℝ) 1 ∩ u ⁻¹' Ioi R) :=
    (hucont.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hSeq : {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y} =
      (Ioo (-1:ℝ) 1 ∩ u ⁻¹' Ioi (R/2) ∩ (Ioo (-1:ℝ) 1 ∩ u ⁻¹' Ioi R)ᶜ) ∩
        {y : ℝ | α*η ≤ a0 * N y} := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, mem_Ioi, hu, not_and, not_lt]
    constructor
    · rintro ⟨hy, h1, h2, h3⟩
      exact ⟨⟨⟨hy, h1⟩, fun _ => h2⟩, h3⟩
    · rintro ⟨⟨⟨hy, h1⟩, h2⟩, h3⟩
      exact ⟨hy, h1, h2 hy, h3⟩
  have hSm : MeasurableSet {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y} := by
    rw [hSeq]
    exact ((hA1.measurableSet).inter (hA2.measurableSet.compl)).inter hNm
  have hSsub : {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y} ⊆ Ioo (-1:ℝ) 1 :=
    fun y hy => hy.1
  have hSu : ∀ y ∈ {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y},
      R/2 < u y ∧ u y ≤ R := fun y hy => ⟨hy.2.1, hy.2.2.1⟩
  have hg' : ∀ y ∈ Ioo (-1:ℝ) 1, 1 ≤ g y ∧ g y ≤ 2 := fun y hy => hgv y (Ioo_subset_Icc_self hy)
  have htrav := traversal_measure (b := -1) (d := 1) hR hVpos hκpos hucont
    (hwcont) hg' hu' hwd hnn _ hSm hSsub hSu hκw
  refine htrav.trans (ENNReal.ofReal_le_ofReal ?_)
  have hc2 := arc_constant σ c (√(α*η)) R hσ hσ1 hc hs hR
  rw [hsq] at hc2
  exact hc2

/-- Dyadic covering (L6, abstract): if the sets `{y ∈ S | R/2 < u ≤ R}` have measure at most
`K R^{σ/2}` for every `R > 0`, then `{y ∈ S | 0 < u ≤ ρ}` has measure at most
`K ρ^{σ/2} / (1 - (1/2)^{σ/2})`. -/
theorem dyadic_volume {σ K ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hK : 0 ≤ K) (S : Set ℝ) (u : ℝ → ℝ)
    (hcov : ∀ R : ℝ, 0 < R → volume {y | y ∈ S ∧ R/2 < u y ∧ u y ≤ R} ≤
      ENNReal.ofReal (K * R^(σ/2))) :
    volume {y | y ∈ S ∧ 0 < u y ∧ u y ≤ ρ} ≤
      ENNReal.ofReal (K * ρ^(σ/2) / (1 - (1/2:ℝ)^(σ/2))) := by
  have hq0 : (0:ℝ) ≤ (1/2:ℝ)^(σ/2) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (1/2:ℝ)^(σ/2) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hsub : {y | y ∈ S ∧ 0 < u y ∧ u y ≤ ρ} ⊆
      ⋃ j : ℕ, {y | y ∈ S ∧ ρ*(1/2:ℝ)^j/2 < u y ∧ u y ≤ ρ*(1/2:ℝ)^j} := by
    rintro y ⟨hyS, hu0, huρ⟩
    have hex : ∃ j : ℕ, ρ*(1/2:ℝ)^j/2 < u y := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hu0 hρ) (by norm_num : (1/2:ℝ) < 1)
      exact ⟨n, by
        have : ρ*(1/2:ℝ)^n < u y := by
          have := mul_lt_mul_of_pos_left hn hρ
          rwa [mul_div_cancel₀ _ hρ.ne'] at this
        linarith⟩
    obtain ⟨j, hj, hmin⟩ : ∃ j : ℕ, ρ*(1/2:ℝ)^j/2 < u y ∧
        ∀ k < j, ¬ (ρ*(1/2:ℝ)^k/2 < u y) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hle : u y ≤ ρ*(1/2:ℝ)^j := by
      cases j with
      | zero => simpa using huρ
      | succ k =>
        have h1 := hmin k (Nat.lt_succ_self k)
        push Not at h1
        have e : ρ*(1/2:ℝ)^(k+1) = ρ*(1/2:ℝ)^k/2 := by rw [pow_succ]; ring
        rw [e]; exact h1
    exact Set.mem_iUnion.2 ⟨j, hyS, hj, hle⟩
  have hterm : ∀ j : ℕ, K*(ρ*(1/2:ℝ)^j)^(σ/2) = (K*ρ^(σ/2)) * ((1/2:ℝ)^(σ/2))^j := by
    intro j
    rw [Real.mul_rpow hρ.le (by positivity)]
    have hpow : ((1/2:ℝ)^j)^(σ/2) = ((1/2:ℝ)^(σ/2))^j := by
      rw [← Real.rpow_natCast (1/2:ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow]; ring
  have hsum : Summable (fun j : ℕ => (K*ρ^(σ/2)) * ((1/2:ℝ)^(σ/2))^j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hnn : ∀ j : ℕ, 0 ≤ (K*ρ^(σ/2)) * ((1/2:ℝ)^(σ/2))^j :=
    fun j => mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hρ.le _)) (pow_nonneg hq0 _)
  calc volume {y | y ∈ S ∧ 0 < u y ∧ u y ≤ ρ}
      ≤ volume (⋃ j : ℕ, {y | y ∈ S ∧ ρ*(1/2:ℝ)^j/2 < u y ∧ u y ≤ ρ*(1/2:ℝ)^j}) :=
        measure_mono hsub
    _ ≤ ∑' j : ℕ, volume {y | y ∈ S ∧ ρ*(1/2:ℝ)^j/2 < u y ∧ u y ≤ ρ*(1/2:ℝ)^j} :=
        measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * (ρ*(1/2:ℝ)^j)^(σ/2)) := by
        refine tsum_le_tsum (fun j => ?_)
        have hR : 0 < ρ*(1/2:ℝ)^j := by positivity
        have := hcov (ρ*(1/2:ℝ)^j) hR
        exact this
    _ = ∑' j : ℕ, ENNReal.ofReal ((K*ρ^(σ/2)) * ((1/2:ℝ)^(σ/2))^j) := by
        refine tsum_congr (fun j => ?_)
        rw [hterm j]
    _ = ENNReal.ofReal (∑' j : ℕ, (K*ρ^(σ/2)) * ((1/2:ℝ)^(σ/2))^j) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn hsum).symm
    _ = ENNReal.ofReal (K * ρ^(σ/2) / (1 - (1/2:ℝ)^(σ/2))) := by
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        ring

/-- L6 (one label, dyadic sum): `|{r_l ≤ ρ, N_l ≥ α n₀}| ≤ C₃ ρ^{σ/2}/√(αη)` with
`C₃ = (8+4/c)/(1-(1/2)^{σ/2})`. -/
theorem label_dyadic (σ c C a0 η α ρ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hc : 0 < c)
    (ha0 : 0 < a0) (hη : 0 < η) (hα : 0 < α) (hρ : 0 < ρ)
    (r g M N : ℝ → ℝ)
    (hr : ∀ y ∈ Icc (-1:ℝ) 1, 0 < r y)
    (hrd : ∀ y ∈ Icc (-1:ℝ) 1, HasDerivAt r (deriv r y) y ∧
      HasDerivAt (deriv r) (deriv (deriv r) y) y)
    (hg2 : ∀ y, HasDerivAt g (deriv g y) y ∧ HasDerivAt (deriv g) (deriv (deriv g) y) y)
    (hgv : ∀ y ∈ Icc (-1:ℝ) 1, 1 ≤ g y ∧ g y ≤ 2)
    (hgeq : ∀ y ∈ Ioo (-1:ℝ) 1, -deriv (deriv g) y = C*a0*M y * g y)
    (hN : ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ N y)
    (hsec : ∀ y ∈ Ioo (-1:ℝ) 1, deriv (deriv r) y ≥ c*a0*N y*(r y)^(1-σ) - C*a0*M y*r y)
    (hNm : MeasurableSet {y : ℝ | α*η ≤ a0 * N y}) :
    volume {y | y ∈ Ioo (-1:ℝ) 1 ∧ r y ≤ ρ ∧ α*η ≤ a0*N y} ≤
      ENNReal.ofReal ((8 + 4/c)/(1-(1/2:ℝ)^(σ/2)) * ρ^(σ/2) / √(α*η)) := by
  set S : Set ℝ := {y | y ∈ Ioo (-1:ℝ) 1 ∧ α*η ≤ a0*N y} with hS
  set u : ℝ → ℝ := fun y => r y / g y with hu
  have hαη : 0 < α*η := mul_pos hα hη
  have hK : 0 ≤ (8 + 4/c)/√(α*η) := by positivity
  have hcov : ∀ R : ℝ, 0 < R → volume {y | y ∈ S ∧ R/2 < u y ∧ u y ≤ R} ≤
      ENNReal.ofReal ((8 + 4/c)/√(α*η) * R^(σ/2)) := by
    intro R hR
    have hla := label_arc σ c a0 η α R C hσ hσ1 hc ha0 hη hα hR r g M N hr hrd hg2 hgv hgeq hN hsec hNm
    have heq : {y | y ∈ S ∧ R/2 < u y ∧ u y ≤ R} =
        {y | y ∈ Ioo (-1:ℝ) 1 ∧ R/2 < r y / g y ∧ r y / g y ≤ R ∧ α*η ≤ a0*N y} := by
      ext y; simp only [hS, hu, mem_ofPred_eq]; tauto
    rw [heq]
    refine hla.trans (ENNReal.ofReal_le_ofReal ?_)
    apply le_of_eq; ring
  have hdy := dyadic_volume hσ hρ hK S u hcov
  refine (measure_mono ?_).trans (hdy.trans (le_of_eq (by congr 1; ring)))
  rintro y ⟨hyI, hrρ, hN1⟩
  have hyc : y ∈ Icc (-1:ℝ) 1 := Ioo_subset_Icc_self hyI
  have hgy := hgv y hyc
  have hry := hr y hyc
  refine ⟨⟨hyI, hN1⟩, ?_, ?_⟩
  · show 0 < r y / g y
    exact div_pos hry (by linarith [hgy.1])
  · show r y / g y ≤ ρ
    have : r y / g y ≤ r y := div_le_self hry.le hgy.1
    linarith

/-- L7 (pointwise): the labels `l ≠ i` whose rank `#{j ≠ i : v j ≤ v l}` is below `m`
number at most `m`. -/
theorem small_rank_pointwise {n : ℕ} (i : Fin n) (v : Fin n → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ((Finset.univ.filter (fun l => l ≠ i ∧
      ((Finset.univ.filter (fun j => j ≠ i ∧ v j ≤ v l)).card : ℝ) < m)).card : ℝ) ≤ m := by
  have hΛ : ∀ l : Fin n, (Finset.univ.filter (fun j => j ≠ i)).filter (fun j => v j ≤ v l) =
      Finset.univ.filter (fun j => j ≠ i ∧ v j ≤ v l) := by
    intro l; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have key := rank_small_count (Finset.univ.filter (fun j => j ≠ i)) v hm
  simp only [hΛ] at key
  convert key using 3
  ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- L7 (weighted, lintegral): summing over labels `l` the weighted indicator of
`{y | l ≠ i, rank_l(y) < m}` gives at most `m` times the total weight. -/
theorem small_rank_lintegral {n : ℕ} (i : Fin n) (v : ℝ → Fin n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (w : ℝ → ℝ≥0∞) (hwm : Measurable w)
    (hmeas : ∀ l : Fin n, MeasurableSet {y | l ≠ i ∧
      ((Finset.univ.filter (fun j => j ≠ i ∧ v y j ≤ v y l)).card : ℝ) < m}) :
    ∑ l : Fin n, ∫⁻ y, {y | l ≠ i ∧
      ((Finset.univ.filter (fun j => j ≠ i ∧ v y j ≤ v y l)).card : ℝ) < m}.indicator w y ≤
      ENNReal.ofReal m * ∫⁻ y, w y := by
  rw [← lintegral_finsetSum' _ (fun l _ => (hwm.indicator (hmeas l)).aemeasurable)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun y => ?_)
  have hcount : ∑ l : Fin n, {y' | l ≠ i ∧
      ((Finset.univ.filter (fun j => j ≠ i ∧ v y' j ≤ v y' l)).card : ℝ) < m}.indicator w y =
      ((Finset.univ.filter (fun l => l ≠ i ∧
        ((Finset.univ.filter (fun j => j ≠ i ∧ v y j ≤ v y l)).card : ℝ) < m)).card : ℝ≥0∞) * w y := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hcount]
  have hle := small_rank_pointwise i (v y) hm
  calc ((Finset.univ.filter (fun l => l ≠ i ∧
        ((Finset.univ.filter (fun j => j ≠ i ∧ v y j ≤ v y l)).card : ℝ) < m)).card : ℝ≥0∞) * w y
      ≤ ENNReal.ofReal m * w y := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hle

end RepulsiveChaos
