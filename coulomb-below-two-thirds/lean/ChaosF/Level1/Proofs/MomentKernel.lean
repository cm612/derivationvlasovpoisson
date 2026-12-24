module
public import ChaosF.Level1.Proofs.MomentLinear
public import ChaosF.Level1.Proofs.PolarMoment
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Tactic

@[expose] public section
open MeasureTheory Set Metric
open CoulombCutoff (Pos)
open scoped ENNReal
namespace ChaosF.Proofs

theorem bump_bound (ψ : Fin 4→ℝ→ℝ) (a b : Fin 4→ℝ)
    (hc : ∀ l,Continuous (ψ l)) (hs : ∀ l u,ψ l u≠0→a l < u ∧ u < b l) :
    ∃ M : ℝ,0≤ M ∧ ∀ u,∑ l,|ψ l u|≤M := by
  classical
  have hh (l : Fin 4) : ∃ M : ℝ,0≤ M ∧ ∀ u,|ψ l u|≤M := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a:=a l) (b:=b l)).exists_bound_of_continuousOn (hc l).continuousOn
    refine ⟨max C 0,le_max_right _ _,fun u=>?_⟩
    by_cases h : ψ l u=0
    · simp [h]
    · have hh : |ψ l u|≤C := by simpa [Real.norm_eq_abs] using hC u ⟨(hs l u h).1.le,(hs l u h).2.le⟩
      exact hh.trans (le_max_left _ _)
  choose C hC0 hC using hh
  exact ⟨∑ l,C l,Finset.sum_nonneg fun l _=>hC0 l,fun u=>Finset.sum_le_sum fun l _=>hC l u⟩

theorem cutoff_bound (χ : ℝ→ℝ) (hc : Continuous χ) (h0 : ∀ r≤3/4,χ r=0)
    (h1 : ∀ r,1≤r→χ r=1) : ∃ M : ℝ,1≤M ∧ ∀ u,|χ u|≤M := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(3/4:ℝ)) (b:=1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun u=>?_⟩
  by_cases h : u≤3/4
  · simp [h0 u h]
  by_cases h' : 1≤u
  · simp [h1 u h']
  · have hh : |χ u|≤C := by simpa [Real.norm_eq_abs] using hC u ⟨by linarith,by linarith⟩
    exact hh.trans (le_max_left _ _)

theorem moment_kernel_exists_of_radial
    (rf : (ℝ→ℝ)→Pos→Pos)
    (hrf : ∀ k x,rf k x=if x=0 then 0 else (k ‖x‖/‖x‖) • x)
    (χ₀ : ℝ → ℝ) (hχ₀ : ContDiff ℝ (⊤ : ℕ∞) χ₀) (hχ0 : ∀ r ≤ 3 / 4, χ₀ r = 0)
    (hχ1 : ∀ r, 1 ≤ r → χ₀ r = 1) (ψ : Fin 4 → ℝ → ℝ) (a b : Fin 4 → ℝ)
    (hψ : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l)) (hψ0 : ∀ l u, 0 ≤ ψ l u) (hψne : ∀ l, ∃ u, ψ l u ≠ 0)
    (hψs : ∀ l u, ψ l u ≠ 0 → a l < u ∧ u < b l) (ha : ∀ l, 1 / 2 ≤ a l) (hab : ∀ l, a l < b l)
    (hb34 : ∀ l, b l ≤ 3 / 4) (hord : ∀ l l' : Fin 4, l < l' → b l ≤ a l') (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ρ : ℝ, 0 < ε → 2 * ε ≤ ρ → ∀ k : ℝ → ℝ, ContinuousOn k (Ioi 0) →
      (∀ r, ε ≤ r → k r = (r ^ 2)⁻¹) → (∀ r, 0 < r → |k r| ≤ C₁ * ((ε + r) ^ 2)⁻¹) →
      ∃ c : Fin 4 → ℝ, (∀ l, |c l| ≤ C) ∧
        have D : Pos → Pos := fun x => rf k x -
          rf (fun r => (r ^ 2)⁻¹ * (χ₀ (r / ρ) + ∑ l, c l * ψ l (r / ρ))) x
        (∀ x, ρ < ‖x‖ → D x = 0) ∧ (∀ x, ‖D x‖ ≤ C * (ε + ‖x‖) ^ (-(2 : ℝ))) ∧
        ∀ j < 8, ∀ L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Pos) ℝ,
          ∫ x, L (fun _ => x) • D x = 0 := by
  classical
  obtain ⟨Mχ,hMχ,hχ⟩ := cutoff_bound χ₀ hχ₀.continuous hχ0 hχ1
  obtain ⟨Mψ,hMψ,hψB⟩ := bump_bound ψ a b (fun l=>(hψ l).continuous) hψs
  obtain ⟨Cc,hCc,hcoeff⟩ := moment_coefficients ψ a b (fun l=>(hψ l).continuous) hψ0 hψne hψs ha hab hb34 hord
    (C₁+Mχ) (by linarith)
  let M := Mχ+Cc*Mψ
  have hM : 0≤ M := by dsimp [M];positivity
  let C := max Cc (C₁+4*M)
  have hC : 0≤ C := hCc.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ε ρ hε hερ k hk hkout hkB
  have hρ : 0< ρ := by linarith
  let B := (Ioo (0:ℝ) 1).indicator (fun u=>(ρ*u)^2*k (ρ*u)-χ₀ u)
  have hBc : ContinuousOn (fun u=>(ρ*u)^2*k (ρ*u)-χ₀ u) (Ioo (0:ℝ) 1) := by
    apply ContinuousOn.sub _ hχ₀.continuous.continuousOn
    apply ContinuousOn.mul (by fun_prop)
    exact hk.comp (continuous_const.mul continuous_id).continuousOn (fun u hu=>mul_pos hρ hu.1)
  have hBm : Measurable B := by
    have h := ContinuousOn.measurable_piecewise hBc (continuous_const (y:= (0:ℝ))).continuousOn measurableSet_Ioo
    convert h using 1
    funext u;by_cases hu : u∈Ioo (0:ℝ) 1 <;> simp [B,hu,Set.piecewise]
  have hBs (u : ℝ) (hu : u∉Ioo (0:ℝ) 1) : B u=0 := indicator_of_notMem hu _
  have hBbound (u : ℝ) : |B u|≤C₁+Mχ := by
    by_cases hu : u∈Ioo (0:ℝ) 1
    · rw [show B u=(ρ*u)^2*k (ρ*u)-χ₀ u from indicator_of_mem hu _]
      have hr : 0< ρ*u := mul_pos hρ hu.1
      have ht : (ρ*u)^2*|k (ρ*u)|≤C₁ := by
        calc _ ≤ (ρ*u)^2*(C₁*((ε+ρ*u)^2)⁻¹) :=
              mul_le_mul_of_nonneg_left (hkB _ hr) (sq_nonneg _)
          _ = C₁*((ρ*u)^2/(ε+ρ*u)^2) := by ring
          _ ≤ C₁*1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith)) hC₁
          _ = _ := mul_one _
      exact (abs_sub _ _).trans (by rw [abs_mul,abs_of_nonneg (sq_nonneg _)];linarith [hχ u])
    · rw [hBs u hu,abs_zero];linarith
  obtain ⟨c,hc,hcm⟩ := hcoeff B hBm hBbound hBs
  let S (u : ℝ) := χ₀ u+∑ l,c l*ψ l u
  let q (r : ℝ) := k r-(r^2)⁻¹*S (r/ρ)
  let D (x : Pos) := rf k x - rf (fun r=>(r^2)⁻¹*S (r/ρ)) x
  have hSbound (u : ℝ) : |S u|≤M := by
    unfold S M
    refine (abs_add_le _ _).trans (add_le_add (hχ u) ?_)
    calc _≤∑ l,|c l*ψ l u| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ l,Cc*|ψ l u| := Finset.sum_le_sum fun l _=>by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc l) (abs_nonneg _)
      _≤Cc*Mψ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hψB u) hCc
  have hψzero (l : Fin 4) (u : ℝ) (hu : u≤1/2 ∨ 3/4≤u) : ψ l u=0 := by
    by_contra hn
    obtain ⟨h1,h2⟩ := hψs l u hn
    rcases hu with h|h <;> linarith [ha l,hb34 l]
  have hSsmall (u : ℝ) (hu : u≤1/2) : S u=0 := by
    simp [S,hχ0 u (by linarith),fun l=>hψzero l u (Or.inl hu)]
  have hSlarge (u : ℝ) (hu : 1≤u) : S u=1 := by
    simp [S,hχ1 u hu,fun l=>hψzero l u (Or.inr (by linarith))]
  have hscaled (u : ℝ) (hu : 0< u) :
      (ρ*u)^2*q (ρ*u)=B u-∑ l,c l*ψ l u := by
    have hr : 0< ρ*u := mul_pos hρ hu
    unfold q
    rw [show ρ*u/ρ=u by field_simp]
    have hmul : (ρ*u)^2*((ρ*u)^2)⁻¹=1 := mul_inv_cancel₀ (by positivity)
    rw [mul_sub,←mul_assoc,hmul,one_mul]
    by_cases hu' : u<1
    · rw [show B u=(ρ*u)^2*k (ρ*u)-χ₀ u from indicator_of_mem (show u∈Ioo (0:ℝ) 1 from ⟨hu,hu'⟩) _]
      unfold S;ring
    · have hu1 : 1≤u := le_of_not_gt hu'
      have hερ' : ε≤ρ*u := by nlinarith
      rw [hkout _ hερ',hmul,hSlarge u hu1,hBs u (by simp [hu'])]
      simp [fun l=>hψzero l u (Or.inr (by linarith))]
  have hrad (x : Pos) (hx : x≠0) : D x=(q ‖x‖/‖x‖) • x := by
    simp only [D,hrf,if_neg hx,q]
    rw [←sub_smul,sub_div]
  have hD0 : D 0=0 := by simp [D,hrf]
  have hDnorm (x : Pos) (hx : x≠0) : ‖D x‖=|q ‖x‖| := by
    rw [hrad x hx,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (norm_pos_iff.mpr hx)]
    field_simp
  have hqnorm (r : ℝ) (hr : 0< r) : |q r|≤(C₁+4*M)*((ε+r)^2)⁻¹ := by
    by_cases h : r/ρ≤1/2
    · rw [show q r=k r by simp [q,hSsmall _ h]]
      exact (hkB r hr).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hεr : ε≤r := by
        have h' := (lt_div_iff₀ hρ).mp (lt_of_not_ge h)
        linarith
      have hinv : (r^2)⁻¹≤4*((ε+r)^2)⁻¹ := by
        rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc |q r|≤|k r|+|(r^2)⁻¹*S (r/ρ)| := abs_sub _ _
        _≤C₁*((ε+r)^2)⁻¹ + (4*((ε+r)^2)⁻¹)*M := by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r^2)⁻¹)]
          exact add_le_add (hkB r hr) (mul_le_mul hinv (hSbound _) (abs_nonneg _) (by positivity))
        _=_ := by ring
  refine ⟨c,fun l=>(hc l).trans (le_max_left _ _),?_⟩
  change (∀ x,ρ<‖x‖→D x=0)∧(∀ x,‖D x‖≤C*(ε+‖x‖)^(-(2:ℝ)))∧_
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have hnx : x≠0 := norm_pos_iff.mp (hρ.trans hx)
    rw [hrad x hnx]
    have hq : q ‖x‖=0 := by
      rw [show q ‖x‖=k ‖x‖-(‖x‖^2)⁻¹*S (‖x‖/ρ) from rfl,
        hkout _ (by linarith),hSlarge _ ((le_div_iff₀ hρ).mpr (by linarith))]
      ring
    simp [hq]
  · intro x
    by_cases hx : x=0
    · subst x; rw [hD0,norm_zero];positivity
    · rw [hDnorm x hx,Real.rpow_neg (by positivity),Real.rpow_two]
      exact (hqnorm _ (norm_pos_iff.mpr hx)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro j hj L
    have hDodd (x : Pos) : D (-x)=-D x := by
      by_cases hx : x=0
      · simp [hx,hD0]
      · rw [hrad x hx,hrad (-x) (neg_ne_zero.mpr hx),norm_neg,smul_neg]
    by_cases hje : Even j
    · exact polar_even_moment D j hje L hDodd
    · have hjo : ∃ i : Fin 4,j=oddMoment i := by
        have hjodd : Odd j := Nat.not_even_iff_odd.mp hje
        obtain ⟨k,hk⟩ := hjodd
        refine ⟨⟨k,by omega⟩,?_⟩
        simp [oddMoment,hk]
      obtain ⟨i,rfl⟩ := hjo
      have hDpolar (r : ℝ) (hr : 0< r) (w : Pos) (hw : ‖w‖=1) : D (r • w)=q r • w := by
        have hn : ‖r • w‖=r := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hw,mul_one]
        rw [hrad _ (norm_pos_iff.mp (hn.symm ▸ hr)),hn,smul_smul,div_mul_cancel₀ _ hr.ne']
      rw [polar_multilinear_moment D q (oddMoment i) L hDpolar]
      have hm : ∫ r in Ioi (0:ℝ),r^(oddMoment i+2)*q r=0 := by
        let m := oddMoment i
        let F (r : ℝ) := r^(m+2)*q r
        have hchange := integral_comp_mul_left_Ioi' F (0:ℝ) hρ
        simp only [mul_zero,smul_eq_mul] at hchange
        have hF (u : ℝ) (hu : u∈Ioi (0:ℝ)) :
            F (ρ*u)=ρ^m*(u^m*(B u-∑ l,c l*ψ l u)) := by
          unfold F
          rw [pow_add,mul_assoc,hscaled u hu]
          rw [mul_pow]
          ring
        have hwhole : (∫ u in Ioi (0:ℝ),u^m*(B u-∑ l,c l*ψ l u))=0 := by
          rw [←integral_indicator measurableSet_Ioi]
          have he : (Ioi (0:ℝ)).indicator (fun u=>u^m*(B u-∑ l,c l*ψ l u))=fun u=>u^m*(B u-∑ l,c l*ψ l u) := by
            funext u
            by_cases hu : u∈Ioi (0:ℝ)
            · simp [hu]
            · have hu' : u≤0 := le_of_not_gt hu
              simp [hu,hBs u (by simp [not_lt.mpr hu']),fun l=>hψzero l u (Or.inl (by linarith))]
          rw [he];exact hcm i
        change (∫ r in Ioi (0:ℝ),F r)=0
        rw [←hchange,setIntegral_congr_fun measurableSet_Ioi hF,integral_const_mul,hwhole,mul_zero,mul_zero]
      rw [hm,zero_smul]

end ChaosF.Proofs
