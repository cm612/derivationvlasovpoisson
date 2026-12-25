module
public import RepulsiveChaos.Fast.Passage.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem force_localCount_sqrt (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 < r) :
    dimForce p r ≤ 4*ProfileFamily.Cg*p.lam*Real.sqrt ((1+r)^(-3:ℝ)) := by
  have hlam := hp.2.2.2.2.2.2.2.1
  have hσ := hp.2.2.2.2.2.2.1
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hbase : 0 < 1+r := by positivity
  have hs : (Real.sqrt ((1+r)^(-3:ℝ)))^2 = ((1+r)^3)⁻¹ := by
    rw [Real.sq_sqrt (by positivity),Real.rpow_neg hbase.le,Real.rpow_ofNat]
  have hsmall : r ≤ 1 → 1 ≤ 4*Real.sqrt ((1+r)^(-3:ℝ)) := by
    intro hh
    apply (sq_le_sq₀ zero_le_one (by positivity)).1
    rw [mul_pow,hs]
    have hb : (1+r)^3 ≤ 16 := (pow_le_pow_left₀ (by positivity) (show 1+r ≤ 2 by linarith) 3).trans (by norm_num)
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (by nlinarith)
  by_cases h : r ≤ 1
  · have ht : r^(1-p.sigma) ≤ 1 := Real.rpow_le_one (by linarith) h (by linarith)
    calc
      _ ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma)) := dimForce_le_pow hp.2.2.2.2.2.1 hσ hlam.le hr
      _ ≤ ProfileFamily.Cg*(p.lam*1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hlam.le) hCg.le
      _ ≤ ProfileFamily.Cg*(p.lam*(4*Real.sqrt ((1+r)^(-3:ℝ)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by simpa using hsmall h) hlam.le) hCg.le
      _ = _ := by ring
  · have hr1 : 1 ≤ r := (le_of_not_ge h)
    have ht : r^(-2:ℝ) ≤ 4*Real.sqrt ((1+r)^(-3:ℝ)) := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).1
      rw [Real.rpow_neg hr.le,Real.rpow_ofNat,mul_pow,hs,inv_pow,← pow_mul]
      norm_num
      have hb : (1+r)^3 ≤ 16*r^4 := by
        calc
          _ ≤ (2*r)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = 8*r^3 := by ring
          _ ≤ 16*r^4 := by nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) (show 0 ≤ r^3 by positivity)]
      rw [← div_eq_mul_inv,inv_eq_one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa using hb)
    calc
      _ ≤ ProfileFamily.Cg*(p.lam*r^(-2:ℝ)) := dimForce_le_inv_sq hp.2.2.2.2.2.1 hσ hlam.le hr
      _ ≤ ProfileFamily.Cg*(p.lam*(4*Real.sqrt ((1+r)^(-3:ℝ)))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hlam.le) hCg.le
      _ = _ := by ring

theorem force_localCount_young (p : StressParams) (hp : p.Valid) (r d : ℝ) (hr : 0 < r) (hd : 0 < d) :
    dimForce p r ≤ 2*ProfileFamily.Cg*p.lam*(d*(1+r)^(-3:ℝ)+d⁻¹) := by
  refine (force_localCount_sqrt p hp r hr).trans ?_
  have h0 : 0 ≤ (1+r)^(-3:ℝ) := by positivity
  have hc := sq_nonneg (d*Real.sqrt ((1+r)^(-3:ℝ))-1)
  have hsq := Real.sq_sqrt h0
  have hy : 2*Real.sqrt ((1+r)^(-3:ℝ)) ≤ d*(1+r)^(-3:ℝ)+d⁻¹ := by
    have hh : 2*Real.sqrt ((1+r)^(-3:ℝ))*d ≤ (d*(1+r)^(-3:ℝ)+d⁻¹)*d := by
      rw [add_mul,inv_mul_cancel₀ hd.ne']
      nlinarith [congrArg (fun x : ℝ => d^2*x) hsq]
    exact (le_of_mul_le_mul_right hh hd)
  have hlam := hp.2.2.2.2.2.2.2.1.le
  calc
    _ = 2*ProfileFamily.Cg*p.lam*(2*Real.sqrt ((1+r)^(-3:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by have := zero_lt_one.trans_le (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg); positivity)

theorem accel_localCount_young {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H τ d : ℝ) (hH : 1 ≤ H) (hd : 0 < d) (ht : τ/H ∈ Icc 0 p.T) (i : Fin n) :
    ‖scaledAccel p a H τ i‖ ≤
      2*ProfileFamily.Cg*ell p H*(d*localCountM a H τ i+(p.k:ℝ)/d)+‖a.f (τ/H) i‖/H^2 := by
  have hHp : 0 < H := by linarith
  rw [fast_scaledAccel_split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    have hterm (l : Fin n) (hl : l ∈ Finset.univ.filter (fun l => l ≠ i)) :
        ‖scaledForce p a H τ i l • scaledN a H τ i l‖ ≤ 2*ProfileFamily.Cg*ell p H*(d*(1+scaledR a H τ i l)^(-3:ℝ)+d⁻¹) := by
      have hil := (Finset.mem_filter.mp hl).2.symm
      have hr := ha.distinct _ ht i l hil
      have hFn : 0 ≤ scaledForce p a H τ i l := div_nonneg (dimForce_nonneg ha.valid.2.2.2.2.2.2.2.1.le hr.le) (sq_nonneg _)
      rw [norm_smul,Real.norm_of_nonneg hFn,pressure_scaledN_unit p a ha H τ ht i l hil,mul_one]
      unfold scaledForce ell scaledR
      refine (div_le_div_of_nonneg_right (force_localCount_young p ha.valid _ d hr hd) (sq_nonneg _)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left
    · unfold localCountM
      have he : Finset.univ.filter (fun l : Fin n => l ≠ i) = Finset.univ.filter (fun l : Fin n => i ≠ l) := by ext l; simp [ne_comm]
      rw [he]
      apply add_le_add_right
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast ((Finset.card_filter_le _ _).trans (by simpa using ha.count))
      · positivity
    · unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; have := zero_lt_one.trans_le (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg); positivity
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    ring_nf
    exact le_rfl


theorem scaledV_difference {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ H*s) :
    scaledV a H y i-scaledV a H x i = ∫ t in Icc x y,scaledAccel p a H t i := by
  have hI := fast_scaledAccel_intervalIntegrable p a ha hH hs i
  have hI₀ : IntervalIntegrable (fun t => scaledAccel p a H t i) volume 0 x := hI.mono_set (by
    rw [uIcc_of_le hx,uIcc_of_le (mul_nonneg hH.le hs.1)]
    exact Icc_subset_Icc le_rfl (hxy.trans hy))
  have hI₁ : IntervalIntegrable (fun t => scaledAccel p a H t i) volume x y := hI.mono_set (by
    rw [uIcc_of_le hxy,uIcc_of_le (mul_nonneg hH.le hs.1)]
    exact Icc_subset_Icc hx hy)
  rw [fast_scaledV_repr p a ha hH hs i y ⟨hx.trans hxy,hy⟩,fast_scaledV_repr p a ha hH hs i x ⟨hx,hxy.trans hy⟩,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy,
    ← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁]
  abel

theorem ell_k_le_one (p : StressParams) (hp : p.Valid) (H : ℝ) (hH : 1 ≤ H) :
    ell p H*p.k ≤ 1 := by
  have hN : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp.1)
  have hmul : (p.k:ℝ)*p.lam ≤ 1 := hp.2.2.2.2.2.2.2.2.2.2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hp.2.2.2.2.1.le))
  exact (mul_le_mul_of_nonneg_right (ell_le_lam p hp H hH) (by positivity)).trans (by simpa [mul_comm] using hmul)

/-- P7.4 with the common small-c geometry. The internal force is charged
by Young's inequality, avoiding any time-Cauchy-Schwarz integrability issue. -/
theorem excursion_velocity_osc_at {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (H s rho c K : ℝ) (hK : 1 ≤ K) (hc : 0 < c) (hc1 : c ≤ 1)
    (hgeom : FastGeometryAt c K) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j) (he : retainedExcursion a H s rho i j e)
    (hfast : fastPassage p a H c i j e) (hext : fastExteriorGood a H c i j e) :
    ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
      ‖scaledV a H τ i-scaledV a H τ' i‖ ≤ 4*ProfileFamily.Cg+2*K ∧ ‖scaledV a H τ j-scaledV a H τ' j‖ ≤ 4*ProfileFamily.Cg+2*K := by
  have hH1 := hH.choose_spec.2.1
  have hHp := StressChord.speedScale_pos hH
  have hell : 0 ≤ ell p H := by unfold ell; have hl := ha.valid.2.2.2.2.2.2.2.1; positivity
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  let d := e.2-e.1
  have hd : 0 < d := sub_pos.mpr he.1.2.1
  have hends : e.1 ∈ Icc e.1 e.2 := ⟨le_rfl,he.1.2.1.le⟩
  have hg := hgeom p a ha hσ H s rho hH hs hrho i j e hij he hfast hext e.1 hends
  have hdK : d⁻¹ ≤ 2*K := by
    have hh : 1 ≤ 2*(K*d) := (div_le_iff₀ (by positivity : 0 < K*d)).1 (hg.1.trans hg.2)
    apply (inv_le_iff_one_le_mul₀ hd).2
    nlinarith
  let M (t : ℝ) := localCountM a H t i+localCountM a H t j
  let E (t : ℝ) := (‖a.f (t/H) i‖+‖a.f (t/H) j‖)/H^2
  have hM : IntegrableOn M (Icc e.1 e.2) := (((fast_localCount_continuousOn p a ha hH1 hs i).add
    (fast_localCount_continuousOn p a ha hH1 hs j)).integrableOn_Icc).mono_set (retained_time_mem he)
  have hE0 : IntegrableOn E (Icc 0 (H*s)) := ((fast_exterior_norm_integrable p a ha hHp hs i).add
    (fast_exterior_norm_integrable p a ha hHp hs j)).div_const _
  have hE : IntegrableOn E (Icc e.1 e.2) := hE0.mono_set (retained_time_mem he)
  have hEbound : (∫ t in Icc e.1 e.2,E t) ≤ 2*K := by
    have h0 : d*(∫ t in Icc e.1 e.2,E t) ≤ c := hext
    have h1 : (∫ t in Icc e.1 e.2,E t) ≤ c/d := (le_div_iff₀ hd).2 (by simpa only [mul_comm] using h0)
    exact h1.trans ((div_le_div_of_nonneg_right hc1 hd.le).trans (by simpa [one_div] using hdK))
  have hMbound : ell p H*d*(∫ t in Icc e.1 e.2,M t) ≤ c := hfast
  have hlocal (l : Fin n) (hl : l=i ∨ l=j) :
      (∫ t in Icc e.1 e.2,‖scaledAccel p a H t l‖) ≤ 4*ProfileFamily.Cg+2*K := by
    have hlI := (intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hHp.le hs.1)).1
      (fast_scaledAccel_intervalIntegrable p a ha hHp hs l)
    have hlIe := hlI.mono_set (retained_time_mem he)
    have hdom (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
        ‖scaledAccel p a H t l‖ ≤ 2*ProfileFamily.Cg*ell p H*(d*M t+p.k/d)+E t := by
      refine (accel_localCount_young p a ha H t d hH1 hd (map_time_mem hH1 hs (retained_time_mem he ht)) l).trans ?_
      have hMl : localCountM a H t l ≤ M t := by
        rcases hl with rfl|rfl
        · exact le_add_of_nonneg_right (fast_localCount_nonneg a H t j)
        · exact le_add_of_nonneg_left (fast_localCount_nonneg a H t i)
      have hEl : ‖a.f (t/H) l‖/H^2 ≤ E t := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        rcases hl with rfl|rfl
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hMl hd.le) _) (by positivity)) hEl
    have hconst : IntegrableOn (fun _ : ℝ => (p.k:ℝ)/d) (Icc e.1 e.2) := integrableOn_const (by simp)
    have hMI : IntegrableOn (fun t => d*M t+(p.k:ℝ)/d) (Icc e.1 e.2) := (hM.const_mul d).add hconst
    have hbound := setIntegral_mono_on hlIe.norm ((hMI.const_mul (2*ProfileFamily.Cg*ell p H)).add hE) measurableSet_Icc hdom
    change (∫ t in Icc e.1 e.2,‖scaledAccel p a H t l‖) ≤ ∫ t in Icc e.1 e.2,2*ProfileFamily.Cg*ell p H*(d*M t+p.k/d)+E t at hbound
    rw [integral_add (hMI.const_mul _) hE,integral_const_mul,integral_add (hM.const_mul _) hconst,integral_const_mul,
      setIntegral_const,Real.volume_real_Icc_of_le he.1.2.1.le,smul_eq_mul] at hbound
    have hcalc : 2*ProfileFamily.Cg*ell p H*(d*(∫ t in Icc e.1 e.2,M t)+(e.2-e.1)*((p.k:ℝ)/d)) =
        2*ProfileFamily.Cg*(ell p H*d*(∫ t in Icc e.1 e.2,M t))+2*ProfileFamily.Cg*(ell p H*p.k)  := by
          change 2*ProfileFamily.Cg*ell p H*(d*(∫ t in Icc e.1 e.2,M t)+d*((p.k:ℝ)/d)) = _
          have hh : d*((p.k:ℝ)/d) = p.k := by field_simp [hd.ne']
          rw [hh]
          ring
    rw [hcalc] at hbound
    have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
    nlinarith [ell_k_le_one p ha.valid H hH1, mul_le_mul_of_nonneg_left hMbound hCg0, mul_le_mul_of_nonneg_left (ell_k_le_one p ha.valid H hH1) hCg0]
  have hosc (l : Fin n) (hl : l=i ∨ l=j) (τ τ' : ℝ) (hτ : τ ∈ Icc e.1 e.2) (hτ' : τ' ∈ Icc e.1 e.2) :
      ‖scaledV a H τ l-scaledV a H τ' l‖ ≤ 4*ProfileFamily.Cg+2*K := by
    have hlI := ((intervalIntegrable_iff_integrableOn_Icc_of_le (mul_nonneg hHp.le hs.1)).1
      (fast_scaledAccel_intervalIntegrable p a ha hHp hs l)).mono_set (retained_time_mem he)
    have hb (x y : ℝ) (hx : x ∈ Icc e.1 e.2) (hy : y ∈ Icc e.1 e.2) (hxy : x ≤ y) :
        ‖scaledV a H y l-scaledV a H x l‖ ≤ 4*ProfileFamily.Cg+2*K := by
      rw [scaledV_difference p a ha H s hHp hs l (retained_time_mem he hx).1 hxy (retained_time_mem he hy).2]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_set hlI.norm
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) (Filter.Eventually.of_forall (Icc_subset_Icc hx.1 hy.2))).trans (hlocal l hl))
    rcases le_total τ' τ with hle|hle
    · exact hb τ' τ hτ' hτ hle
    · rw [norm_sub_rev]
      exact hb τ τ' hτ hτ' hle
  intro τ hτ τ' hτ'
  exact ⟨hosc i (Or.inl rfl) τ τ' hτ hτ',hosc j (Or.inr rfl) τ τ' hτ hτ'⟩

end RepulsiveChaos
