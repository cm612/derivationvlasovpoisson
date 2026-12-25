module
public import RepulsiveChaos.Fast.Metric.TrimAffine
public import RepulsiveChaos.Fast.Impact.Oscillation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Uniform polynomial times exponential suppression of the far-frame term. -/
theorem trim_tail_polynomial :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N D : ℝ), 2 ≤ N → 0 < D →
      N^(2*D)*(1+N^(D+2))^2*Real.exp (N^D-N^(D+2)) ≤ K := by
  obtain ⟨K,hK,h⟩ := StressChord.poly_exp_bound 4
  refine ⟨16*K,by positivity,?_⟩
  intro N D hN hD
  have hNp : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let A := N^D
  let R := N^(D+2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hrel : R = A*N^2 := by dsimp [R,A]; rw [Real.rpow_add hNp,Real.rpow_ofNat]
  have hA4 : 4*A ≤ R := by rw [hrel]; nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ N^2 by nlinarith) hA.le]
  have hA2 : N^(2*D) ≤ R^2 := by
    rw [show 2*D=D+D by ring,Real.rpow_add hNp]
    exact (show A*A ≤ R^2 by nlinarith)
  have hExp : Real.exp (A-R) ≤ Real.exp (-(R/2)) := Real.exp_le_exp.mpr (by linarith)
  have hpoly : R^2*(1+R)^2 ≤ 16*(1+R/2)^4 := by
    have h1 : R^2 ≤ (1+R)^2 := pow_le_pow_left₀ hR.le (by linarith) _
    calc
      _ ≤ (1+R)^2*(1+R)^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ 16*(1+R/2)^4 := by
        have h := pow_le_pow_left₀ (show 0 ≤ 1+R by positivity) (show 1+R ≤ 2*(1+R/2) by linarith) 4
        convert h using 1 <;> ring
  change N^(2*D)*(1+R)^2*Real.exp (A-R) ≤ _
  calc
    _ ≤ R^2*(1+R)^2*Real.exp (-(R/2)) := mul_le_mul (mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)) hExp (Real.exp_nonneg _) (by positivity)
    _ ≤ 16*((1+R/2)^4*Real.exp (-(R/2))) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ ≤ _ := by
      have hh := h (R/2) (by positivity)
      have he : Real.exp (-(R/2/2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_of_le_one_right hK he)) (by norm_num)

/-- M5.7: the trim estimate, uniformly in a selection of retained excursions. -/
theorem trim_frame_budget_select (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D = D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 →
    ∀ c : FrameTests d, c.Valid → ∀ select : Fin n → Fin n → ℝ × ℝ → Prop,
      levelBudget p a P H s rho c select ≤
        levelBudget p a P H s rho (trimFrames p c) select +
          ENNReal.ofReal (C * ell p H * (p.k : ℝ) ^ 2) := by
  obtain ⟨C₃,hC₃,htrim⟩ := excursionAffine_trim
  obtain ⟨K,hK,hdecay⟩ := trim_tail_polynomial
  refine ⟨8*C₃*(K+1),by positivity,2,?_⟩
  intro n d p a hp hN ha P H s rho hH hs hrho c hc sel
  have hN' : (2:ℝ) ≤ p.N := by exact_mod_cast hN
  have hNpos : 0 < (p.N:ℝ) := by linarith
  have hDp : 0 < p.D := hp ▸ hD
  have hH1 := hH.choose_spec.2.1
  have hell : 0 ≤ ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  let tail := 2*C₃*(1+(p.N:ℝ)^(p.D+2))^2*Real.exp ((p.N:ℝ)^p.D-(p.N:ℝ)^(p.D+2))
  have htail : 0 ≤ tail := by dsimp [tail]; positivity
  let F (i j : Fin n) (e : ℝ × ℝ) := if retainedExcursion a H s rho i j e ∧ sel i j e then
      ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H c i j e) else 0
  let G (i j : Fin n) (e : ℝ × ℝ) := if retainedExcursion a H s rho i j e ∧ sel i j e then
      ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H (trimFrames p c) i j e) else 0
  have hpair (i j : Fin n) :
      (∑' e,F i j e) ≤ (∑' e,G i j e)+ENNReal.ofReal (4*(p.N:ℝ)^(2*p.D)*tail) := by
    obtain ⟨hfin,hcard⟩ := FastProofs.retained_card_le p a ha H s rho hH hs hrho i j
    let U := hfin.toFinset
    have hU (e : ℝ × ℝ) : e ∈ U ↔ retainedExcursion a H s rho i j e := by simp [U]
    rw [tsum_eq_sum (s:=U) (fun e he => if_neg (fun hh => he ((hU e).2 hh.1))),
      tsum_eq_sum (s:=U) (fun e he => if_neg (fun hh => he ((hU e).2 hh.1)))]
    have htrim_pt (e : ℝ × ℝ) (he : e ∈ U) : F i j e ≤ G i j e+ENNReal.ofReal tail := by
      by_cases hsel : sel i j e
      · have hr := (hU e).1 he
        have ht := map_time_mem hH1 hs (retained_time_mem hr ⟨le_rfl,hr.1.2.1.le⟩)
        have hh := htrim p a ha P H hH c hc i j e ht
        simp only [F,G,hr,hsel,and_self,if_true]
        refine le_trans (ENNReal.ofReal_le_ofReal (add_le_add_right hh _)) ?_
        rw [← add_assoc]
        exact ENNReal.ofReal_add_le
      · simp [F,G,hsel]
    refine (Finset.sum_le_sum htrim_pt).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    apply add_le_add_right
    have hcard' : (U.card:ℝ) ≤ 4*(p.N:ℝ)^(2*p.D) := by
      dsimp [U]
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
    calc
      _ = ENNReal.ofReal ((U.card:ℝ)*tail) := by
        change (U.card:ℝ≥0∞)*ENNReal.ofReal tail = _
        rw [ENNReal.ofReal_mul (show 0 ≤ (U.card:ℝ) by positivity),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard' htail)
  unfold levelBudget
  change ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,F i j e) ≤
    ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,G i j e)+_
  calc
    _ ≤ ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,((∑' e,G i j e)+ENNReal.ofReal (4*(p.N:ℝ)^(2*p.D)*tail))) := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hpair i j
    _ = ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,G i j e) +
        ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (4*(p.N:ℝ)^(2*p.D)*tail)) := by
      rw [← mul_add,← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib]
    _ ≤ _ := by
      apply add_le_add_right
      have hnn : 0 ≤ 4*(p.N:ℝ)^(2*p.D)*tail := by positivity
      have hcount : (∑ i : Fin n,∑ j ∈ Finset.Ioi i,ENNReal.ofReal (4*(p.N:ℝ)^(2*p.D)*tail)) ≤
          ENNReal.ofReal ((p.k:ℝ)^2*(4*(p.N:ℝ)^(2*p.D)*tail)) := by
        calc
          _ ≤ ∑ i : Fin n,∑ j : Fin n,ENNReal.ofReal (4*(p.N:ℝ)^(2*p.D)*tail) :=
            Finset.sum_le_sum (fun _ _ => Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le)
          _ = ENNReal.ofReal ((n:ℝ)^2*(4*(p.N:ℝ)^(2*p.D)*tail)) := by
            simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),mul_assoc]
          _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha.count) _) hnn)
      refine (mul_le_mul_right hcount _).trans ?_
      rw [← ENNReal.ofReal_mul hell]
      apply ENNReal.ofReal_le_ofReal
      have hdec := hdecay (p.N:ℝ) p.D hN' hDp
      have hb : 4*(p.N:ℝ)^(2*p.D)*tail ≤ 8*C₃*(K+1) := by
        dsimp [tail]
        calc
          _ = 8*C₃*((p.N:ℝ)^(2*p.D)*(1+(p.N:ℝ)^(p.D+2))^2*Real.exp ((p.N:ℝ)^p.D-(p.N:ℝ)^(p.D+2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hdec.trans (by linarith)) (by positivity)
      calc
        _ ≤ ell p H*((p.k:ℝ)^2*(8*C₃*(K+1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hell
        _ = _ := by ring

end RepulsiveChaos
