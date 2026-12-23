module

public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Filter Classical
open scoped ENNReal
universe u v

/-- Markov's inequality on a product of independent coordinate functions.
The sample restriction enters only the pointwise comparison, not the means. -/
theorem product_polynomial_tail {α : Type u} [MeasurableSpace α] {N : ℕ}
    (μ : Fin N → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    (X Q : Fin N → α → ℝ) (β : Fin N → ℝ) (ell L : ℝ) (hell : 0 ≤ ell)
    (hQ0 : ∀ j x, 0 ≤ Q j x) (hQi : ∀ j, Integrable (Q j) (μ j))
    (hQmean : ∀ j, (∫ x, Q j x ∂(μ j)) ≤ Real.exp (β j))
    (G : Set (Fin N → α))
    (hG : ∀ Z ∈ G, L ≤ ∑ j, X j (Z j) ∧
      ∀ j, Real.exp (ell*X j (Z j)) ≤ Q j (Z j)) :
    (Measure.pi μ) G ≤ ENNReal.ofReal (Real.exp ((∑ j, β j)-ell*L)) := by
  let P := Measure.pi μ
  let F := fun Z : Fin N → α => ∏ j, Q j (Z j)
  have hF0 : ∀ Z, 0 ≤ F Z := fun Z => Finset.prod_nonneg fun j _ => hQ0 j (Z j)
  have hFi : Integrable F P := Integrable.fintype_prod hQi
  have hFmean : (∫ Z, F Z ∂P) ≤ Real.exp (∑ j, β j) := by
    change (∫ Z, ∏ j, Q j (Z j) ∂P) ≤ _
    rw [integral_fintype_prod_eq_prod Q, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun j _ => integral_nonneg (hQ0 j)) (fun j _ => hQmean j)
  have hsub : G ⊆ {Z : Fin N → α | Real.exp (ell*L) ≤ F Z} := by
    intro Z hZ
    obtain ⟨hm,hq⟩ := hG Z hZ
    calc Real.exp (ell*L) ≤ Real.exp (ell*(∑ j, X j (Z j))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hell)
      _ = ∏ j, Real.exp (ell*X j (Z j)) := by rw [Finset.mul_sum, Real.exp_sum]
      _ ≤ F Z := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun j _ => hq j)
  have hM := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hF0) hFi (Real.exp (ell*L))
  rw [← ofReal_measureReal (μ := P)]
  apply ENNReal.ofReal_le_ofReal
  have hReal : P.real G ≤ P.real {Z : Fin N → α | Real.exp (ell*L) ≤ F Z} := measureReal_mono hsub
  have hp := Real.exp_pos (ell*L)
  calc P.real G ≤ P.real {Z : Fin N → α | Real.exp (ell*L) ≤ F Z} := hReal
    _ ≤ Real.exp (∑ j, β j) / Real.exp (ell*L) := by
      rw [le_div_iff₀ hp]
      nlinarith
    _ = _ := by rw [Real.exp_sub]

theorem signed_poly_nonneg (x : ℝ) : 0 ≤ 1+x+2*x^2 := by
  nlinarith [sq_nonneg (x+1/4)]

theorem exp_le_signed_poly {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1+x+2*x^2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  nlinarith [sq_nonneg x]

theorem exp_le_positive_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1+2*x := by
  have hx : |x| ≤ 1 := by simpa [abs_of_nonneg hx0] using hx1
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]

/-- One-sided quadratic polynomial test with signed centred variables. -/
theorem signed_polynomial_test {α : Type u} [MeasurableSpace α] {N : ℕ}
    (μ : Fin N → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    (X : Fin N → α → ℝ) (ell L : ℝ) (hell : 0 ≤ ell)
    (hX : ∀ j, Integrable (X j) (μ j) ∧ Integrable (fun x => (X j x)^2) (μ j) ∧
      (∫ x, X j x ∂(μ j)) = 0) :
    (Measure.pi μ) {Z : Fin N → α | (∀ j, |ell*X j (Z j)| ≤ 1) ∧ L ≤ ∑ j, X j (Z j)} ≤
      ENNReal.ofReal (Real.exp (2*ell^2*(∑ j, ∫ x, (X j x)^2 ∂(μ j))-ell*L)) := by
  let Q := fun j x => 1+ell*X j x+2*(ell*X j x)^2
  let β := fun j => 2*ell^2*∫ x, (X j x)^2 ∂(μ j)
  have hQ0 : ∀ j x, 0 ≤ Q j x := fun j x => signed_poly_nonneg (ell*X j x)
  have hQi : ∀ j, Integrable (Q j) (μ j) := by
    intro j
    have h := ((integrable_const (1:ℝ)).add ((hX j).1.const_mul ell)).add
      ((hX j).2.1.const_mul (2*ell^2))
    convert h using 1
    funext x; dsimp [Q]; ring
  have hQmean : ∀ j, (∫ x, Q j x ∂(μ j)) ≤ Real.exp (β j) := by
    intro j
    have heq : Q j = fun x => 1+ell*X j x+(2*ell^2)*(X j x)^2 := by funext x; dsimp [Q]; ring
    have hadd := integral_add ((integrable_const (1:ℝ)).add ((hX j).1.const_mul ell))
      ((hX j).2.1.const_mul (2*ell^2))
    simp only [Pi.add_apply] at hadd
    rw [heq, hadd, integral_add (integrable_const _) ((hX j).1.const_mul ell),
      integral_const, integral_const_mul, integral_const_mul, (hX j).2.2]
    simpa [β,add_comm] using Real.add_one_le_exp (β j)
  have h := product_polynomial_tail μ X Q β ell L hell hQ0 hQi hQmean
    {Z : Fin N → α | (∀ j, |ell*X j (Z j)| ≤ 1) ∧ L ≤ ∑ j, X j (Z j)}
    (fun Z hZ => ⟨hZ.2, fun j => exp_le_signed_poly (hZ.1 j)⟩)
  simpa [β,Finset.mul_sum] using h

/-- One-sided linear polynomial test for nonnegative variables. -/
theorem nonnegative_polynomial_test {α : Type u} [MeasurableSpace α] {N : ℕ}
    (μ : Fin N → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    (X : Fin N → α → ℝ) (ell L : ℝ) (hell : 0 ≤ ell)
    (hX : ∀ j, Integrable (X j) (μ j) ∧ ∀ x, 0 ≤ X j x) :
    (Measure.pi μ) {Z : Fin N → α | (∀ j, ell*X j (Z j) ≤ 1) ∧ L ≤ ∑ j, X j (Z j)} ≤
      ENNReal.ofReal (Real.exp (2*ell*(∑ j, ∫ x, X j x ∂(μ j))-ell*L)) := by
  let Q := fun j x => 1+2*(ell*X j x)
  let β := fun j => 2*ell*∫ x, X j x ∂(μ j)
  have hQ0 : ∀ j x, 0 ≤ Q j x := fun j x => by
    dsimp [Q]; have := mul_nonneg hell ((hX j).2 x); linarith
  have hQi : ∀ j, Integrable (Q j) (μ j) := by
    intro j
    have h := (integrable_const (1:ℝ)).add ((hX j).1.const_mul (2*ell))
    convert h using 1
    funext x; dsimp [Q]; ring
  have hQmean : ∀ j, (∫ x, Q j x ∂(μ j)) ≤ Real.exp (β j) := by
    intro j
    have heq : Q j = fun x => 1+(2*ell)*X j x := by funext x; dsimp [Q]; ring
    rw [heq, integral_add (integrable_const _) ((hX j).1.const_mul (2*ell)),
      integral_const, integral_const_mul]
    simpa [β,add_comm] using Real.add_one_le_exp (β j)
  have h := product_polynomial_tail μ X Q β ell L hell hQ0 hQi hQmean
    {Z : Fin N → α | (∀ j, ell*X j (Z j) ≤ 1) ∧ L ≤ ∑ j, X j (Z j)}
    (fun Z hZ => ⟨hZ.2, fun j => exp_le_positive_poly (mul_nonneg hell ((hX j).2 _)) (hZ.1 j)⟩)
  simpa [β,Finset.mul_sum] using h

/-- All the numerical estimates for the two polynomial tests, with slack for a
union of the two signed tails. -/
theorem conditional_test_scales (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (_ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ b > 0,
      let ell := (N : ℝ)^(γ/4)/b
      let L := b*(N : ℝ)^(θ-γ/16)
      let P := (N : ℝ)^(θ+γ/16)
      0 < ell ∧ 1 ≤ P ∧ ell*(b*(N : ℝ)^(-γ)) ≤ 1 ∧
      2*ell^2*((N : ℝ)^(θ-γ)*b^2)-ell*L ≤ -(a+2)*P ∧
      2*ell*((N : ℝ)^(θ-γ)*b)-ell*L ≤ -(a+2)*P := by
  have hlim := (tendsto_rpow_atTop (show 0 < γ/8 by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.1
    ((hlim.eventually_ge_atTop (a+4)).and (Filter.eventually_ge_atTop 1))
  refine ⟨N₀,?_⟩
  intro N hN b hb
  obtain ⟨hbig,hN1⟩ := hN₀ N hN
  let x : ℝ := N
  have hx1 : 1 ≤ x := by change (1:ℝ) ≤ N; exact_mod_cast hN1
  have hx0 : 0 < x := by linarith
  let ell := x^(γ/4)/b
  let L := b*x^(θ-γ/16)
  let P := x^(θ+γ/16)
  change 0 < ell ∧ 1 ≤ P ∧ ell*(b*x^(-γ)) ≤ 1 ∧
      2*ell^2*(x^(θ-γ)*b^2)-ell*L ≤ -(a+2)*P ∧
      2*ell*(x^(θ-γ)*b)-ell*L ≤ -(a+2)*P
  have hP : 1 ≤ P := Real.one_le_rpow hx1 (by positivity)
  have hell : 0 < ell := by dsimp [ell]; positivity
  have hcap : ell*(b*x^(-γ)) = x^(-3*γ/4) := by
    dsimp [ell]
    rw [show x^(γ/4)/b*(b*x^(-γ))=x^(γ/4)*x^(-γ) by field_simp]
    rw [← Real.rpow_add hx0]
    congr 1; ring
  have hquad : ell^2*(x^(θ-γ)*b^2) = x^(θ-γ/2) := by
    dsimp [ell]
    rw [show (x^(γ/4)/b)^2*(x^(θ-γ)*b^2) = x^(γ/4)*x^(γ/4)*x^(θ-γ)
      by field_simp]
    rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
    congr 1; ring
  have hlin : ell*(x^(θ-γ)*b) = x^(θ-3*γ/4) := by
    dsimp [ell]
    rw [show x^(γ/4)/b*(x^(θ-γ)*b)=x^(γ/4)*x^(θ-γ) by field_simp]
    rw [← Real.rpow_add hx0]
    congr 1; ring
  have htail : ell*L = P*x^(γ/8) := by
    dsimp [ell,L,P]
    rw [show x^(γ/4)/b*(b*x^(θ-γ/16))=x^(γ/4)*x^(θ-γ/16) by field_simp]
    rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
    congr 1; ring
  have hq : x^(θ-γ/2) ≤ P := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hl : x^(θ-3*γ/4) ≤ P := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hBig : (a+4)*P ≤ P*x^(γ/8) := by
    rw [mul_comm (a+4) P]; exact mul_le_mul_of_nonneg_left hbig (by linarith)
  refine ⟨hell,hP,?_,?_,?_⟩
  · rw [hcap]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  · rw [show 2*ell^2*(x^(θ-γ)*b^2)=2*(ell^2*(x^(θ-γ)*b^2)) by ring,hquad,htail]
    nlinarith
  · rw [show 2*ell*(x^(θ-γ)*b)=2*(ell*(x^(θ-γ)*b)) by ring,hlin,htail]
    nlinarith

theorem two_tails_absorb (a P : ℝ) (hP : 1 ≤ P) :
    ENNReal.ofReal (Real.exp (-(a+2)*P)) + ENNReal.ofReal (Real.exp (-(a+2)*P)) ≤
    ENNReal.ofReal (Real.exp (-a*P)) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have h2 : 2 ≤ Real.exp (2*P) := (show (2:ℝ) ≤ 2*P+1 by linarith).trans (Real.add_one_le_exp (2*P))
  calc Real.exp (-(a+2)*P) + Real.exp (-(a+2)*P) = 2*Real.exp (-(a+2)*P) := by ring
    _ ≤ Real.exp (2*P)*Real.exp (-(a+2)*P) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-a*P) := by rw [← Real.exp_add]; congr 1; ring

theorem conditional_signed_test_proof (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (α : Type u) [MeasurableSpace α] (μ : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μ j)] (X : Fin N → α → ℝ) (b : ℝ), 0 < b →
      (∀ j, Measurable (X j) ∧ Integrable (X j) (μ j) ∧
        Integrable (fun x => (X j x)^2) (μ j) ∧ (∫ x, X j x ∂(μ j)) = 0) →
      (∑ j, ∫ x, (X j x)^2 ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b^2 →
      (Measure.pi μ)
        {Z : Fin N → α | (∀ j, |X j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧
          b*(N : ℝ)^(θ-η) ≤ |∑ j, X j (Z j)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N : ℝ)^(θ+η))) := by
  obtain ⟨N₀,hN₀⟩ := conditional_test_scales a γ θ hγ hθ ha
  refine ⟨γ/16,by positivity,N₀,?_⟩
  intro N hN α _ μ _ X b hb hX hvariance
  let ell := (N : ℝ)^(γ/4)/b
  let L := b*(N : ℝ)^(θ-γ/16)
  let p := (N : ℝ)^(θ+γ/16)
  obtain ⟨hell,hp,hcap,hquad,_⟩ := hN₀ N hN b hb
  have hell0 := hell.le
  have hOne : ∀ (Y : Fin N → α → ℝ),
      (∀ j, Integrable (Y j) (μ j) ∧ Integrable (fun x => (Y j x)^2) (μ j) ∧
        (∫ x, Y j x ∂(μ j)) = 0) →
      (∑ j, ∫ x, (Y j x)^2 ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b^2 →
      (Measure.pi μ) {Z : Fin N → α | (∀ j, |Y j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧ L ≤ ∑ j,Y j (Z j)}
        ≤ ENNReal.ofReal (Real.exp (-(a+2)*p)) := by
    intro Y hY hvar
    have hsub : {Z : Fin N → α | (∀ j, |Y j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧ L ≤ ∑ j,Y j (Z j)}
        ⊆ {Z : Fin N → α | (∀ j, |ell*Y j (Z j)| ≤ 1) ∧ L ≤ ∑ j,Y j (Z j)} := by
      intro Z hZ
      refine ⟨fun j => ?_,hZ.2⟩
      rw [abs_mul,abs_of_nonneg hell0]
      exact (mul_le_mul_of_nonneg_left (hZ.1 j) hell0).trans hcap
    refine (measure_mono hsub).trans ((signed_polynomial_test μ Y ell L hell0 hY).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 2*ell^2 by positivity)
    linarith
  have hX' : ∀ j, Integrable (X j) (μ j) ∧ Integrable (fun x => (X j x)^2) (μ j) ∧
      (∫ x, X j x ∂(μ j)) = 0 := fun j => (hX j).2
  let Y := fun j x => -(X j x)
  have hY : ∀ j, Integrable (Y j) (μ j) ∧ Integrable (fun x => (Y j x)^2) (μ j) ∧
      (∫ x, Y j x ∂(μ j)) = 0 := by
    intro j
    refine ⟨(hX' j).1.neg, ?_, ?_⟩
    · simpa [Y] using (hX' j).2.1
    · simp [Y, integral_neg, (hX' j).2.2]
  have hYvar : (∑ j, ∫ x, (Y j x)^2 ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b^2 := by
    simpa [Y] using hvariance
  let E1 := {Z : Fin N → α | (∀ j, |X j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧ L ≤ ∑ j,X j (Z j)}
  let E2 := {Z : Fin N → α | (∀ j, |Y j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧ L ≤ ∑ j,Y j (Z j)}
  have hsub : {Z : Fin N → α | (∀ j, |X j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧ L ≤ |∑ j,X j (Z j)|} ⊆ E1 ∪ E2 := by
    intro Z hZ
    by_cases hs : 0 ≤ ∑ j,X j (Z j)
    · left
      exact ⟨hZ.1, by simpa [abs_of_nonneg hs] using hZ.2⟩
    · right
      have hn : ∑ j,X j (Z j) ≤ 0 := le_of_lt (lt_of_not_ge hs)
      refine ⟨fun j => by simpa [Y] using hZ.1 j,?_⟩
      simpa [Y,Finset.sum_neg_distrib,abs_of_nonpos hn] using hZ.2
  exact (measure_mono hsub).trans ((measure_union_le E1 E2).trans
    ((add_le_add (hOne X hX' hvariance) (hOne Y hY hYvar)).trans (two_tails_absorb a p hp)))

theorem conditional_nonnegative_test_proof (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (α : Type u) [MeasurableSpace α] (μ : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μ j)] (X : Fin N → α → ℝ) (b : ℝ), 0 < b →
      (∀ j, Measurable (X j) ∧ Integrable (X j) (μ j) ∧ ∀ x, 0 ≤ X j x) →
      (∑ j, ∫ x, X j x ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b →
      (Measure.pi μ)
        {Z : Fin N → α | (∀ j, X j (Z j) ≤ b*(N : ℝ)^(-γ)) ∧
          b*(N : ℝ)^(θ-η) ≤ ∑ j, X j (Z j)} ≤
        ENNReal.ofReal (Real.exp (-a*(N : ℝ)^(θ+η))) := by
  obtain ⟨N₀,hN₀⟩ := conditional_test_scales a γ θ hγ hθ ha
  refine ⟨γ/16,by positivity,N₀,?_⟩
  intro N hN α _ μ _ X b hb hX hmean
  let ell := (N : ℝ)^(γ/4)/b
  let L := b*(N : ℝ)^(θ-γ/16)
  let p := (N : ℝ)^(θ+γ/16)
  obtain ⟨hell,hp,hcap,_,hlin⟩ := hN₀ N hN b hb
  have hell0 := hell.le
  have hsub : {Z : Fin N → α | (∀ j, X j (Z j) ≤ b*(N : ℝ)^(-γ)) ∧ L ≤ ∑ j,X j (Z j)}
      ⊆ {Z : Fin N → α | (∀ j, ell*X j (Z j) ≤ 1) ∧ L ≤ ∑ j,X j (Z j)} := by
    intro Z hZ
    exact ⟨fun j => (mul_le_mul_of_nonneg_left (hZ.1 j) hell0).trans hcap,hZ.2⟩
  refine (measure_mono hsub).trans ((nonnegative_polynomial_test μ X ell L hell0
      (fun j => (hX j).2)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2*ell by positivity)
  nlinarith

theorem bad_colour_fraction_proof {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι]
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i))
    (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 < ε)
    (hprob : ∀ i, μ (B i) ≤ ENNReal.ofReal p) :
    μ {z | ε * (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter (fun i : ι => z ∈ B i)).card : ℝ)} ≤
      ENNReal.ofReal (p/ε) := by
  classical
  let F := fun z : α => ∑ i : ι, (B i).indicator (fun _ => (1:ℝ)) z
  have hF0 : ∀ z, 0 ≤ F z := by
    intro z
    exact Finset.sum_nonneg fun i _ => by
      by_cases h : z ∈ B i <;> simp [Set.indicator,h]
  have hF : ∀ z, F z = ((Finset.univ.filter (fun i : ι => z ∈ B i)).card : ℝ) := by
    intro z
    simp [F, Set.indicator]
  have hFi : Integrable F μ := integrable_finsetSum _ fun i _ =>
    (integrable_const (1:ℝ)).indicator (hB i)
  have hmean : (∫ z, F z ∂μ) ≤ (Fintype.card ι : ℝ)*p := by
    change (∫ z, ∑ i : ι, (B i).indicator (fun _ => (1:ℝ)) z ∂μ) ≤ _
    rw [integral_finsetSum _ (fun i _ => (integrable_const (1:ℝ)).indicator (hB i))]
    have h : ∀ i : ι, (∫ z, (B i).indicator (fun _ => (1:ℝ)) z ∂μ) ≤ p := by
      intro i
      rw [integral_indicator (hB i),integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hprob i)
      simpa [measureReal_def,ENNReal.toReal_ofReal hp] using hh
    exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hε' : 0 < ε*(Fintype.card ι : ℝ) := mul_pos hε hcard
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF0) hFi
    (ε*(Fintype.card ι : ℝ))
  simp_rw [hF] at hMarkov hmean
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hε]
  apply le_of_mul_le_mul_right _ hcard
  nlinarith

end RepulsiveChaos
