module
public import RepulsiveChaos.Infra.Product.P1

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal
universe u v

/-- Disjoint tuple moment test with nonlocal sample dependence.
Instead of independence of individual weights, it suffices to
bound their joint moments on disjoint tuples. The adaptive incidence
bound and conclusion are unchanged. -/
theorem cur_shift_disjoint_test {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    {N d n : ℕ} (hd : 1≤d) (hn : 1≤n)
    {ι : Type v} [Fintype ι] (support : ι→Finset (Fin N))
    (hcard : ∀ a,(support a).card≤d)
    (T : ι→Ω→ℝ) (hTm : ∀ a,Measurable (T a)) (hT0 : ∀ a Z,0≤T a Z)
    (L : ι→ℝ) (hL0 : ∀ a,0≤L a)
    (hjoint : ∀ f : Fin n→ι,(∀ b c,b≠c→Disjoint (support (f b)) (support (f c))) →
      ∫⁻ Z,∏ b,ENNReal.ofReal (T (f b) Z) ∂P≤∏ b,ENNReal.ofReal (L (f b))) :
    let m := ∑ a,L a
    ∃ G : Set Ω,MeasurableSet G ∧ P Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ w : ι→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈support a),w a*T a Z≤J) →
        (∑ a,w a*T a Z)≤2*Real.exp 1*m+2*(n:ℝ)*d*J := by
  classical
  intro m
  let good : (Fin n→ι)→Prop := fun f=>∀ b c,b≠c→Disjoint (support (f b)) (support (f c))
  let V : Ω→ℝ≥0∞ := fun Z=>∑ f : Fin n→ι,if good f then ∏ b,ENNReal.ofReal (T (f b) Z) else 0
  have hVm : Measurable V := by
    refine Finset.measurable_sum _ (fun f _=>?_ )
    by_cases h : good f
    · simp only [h,ite_true]
      exact Finset.measurable_prod _ (fun b _=>(hTm _).ennreal_ofReal)
    · simp only [h,ite_false]; exact measurable_const
  have hm : 0≤m := Finset.sum_nonneg fun a _=>hL0 a
  have hLe : ∑ a,ENNReal.ofReal (L a)=ENNReal.ofReal m :=
    (ENNReal.ofReal_sum_of_nonneg (fun a _=>hL0 a)).symm
  have hEV : ∫⁻ Z,V Z ∂P≤(ENNReal.ofReal m)^n := by
    rw [←hLe]
    unfold V
    rw [lintegral_finsetSum]
    · calc
        _ ≤ ∑ f : Fin n→ι,∏ b,ENNReal.ofReal (L (f b)) := by
          apply Finset.sum_le_sum
          intro f _
          by_cases h : good f
          · simp only [if_pos h]; exact hjoint f h
          · simp only [if_neg h,lintegral_zero]; exact bot_le
        _ = _ := by
          simpa using (Finset.prod_univ_sum (fun _ : Fin n=>(Finset.univ : Finset ι)) (fun _ a=>ENNReal.ofReal (L a))).symm
    · intro f _
      by_cases h : good f
      · simp only [if_pos h]; exact Finset.measurable_prod _ (fun b _=>(hTm _).ennreal_ofReal)
      · simp only [if_neg h]; exact measurable_const
  have hdet : ∀ (Z : Ω) (w : ι → ℝ) (J : ℝ), (∀ a, 0 ≤ w a ∧ w a ≤ 1) → (0 : ℝ) ≤ J →
      (∀ i, (∑ a ∈ Finset.univ.filter (fun a => i ∈ support a), w a * T a Z) ≤ J) →
      2 * Real.exp 1 * m + 2 * (n : ℝ) * d * J < (∑ a, w a * T a Z) →
      ENNReal.ofReal ((Real.exp 1 * m)^n) < V Z := by
    intro Z w J hw hJ hrow hgt
    let S := ∑ a, w a * T a Z
    have hS : 0 < S := by
      have : 0 ≤ 2 * Real.exp 1 * m + 2 * (n : ℝ) * d * J := by positivity
      exact this.trans_lt hgt
    have hnn : ∀ a, 0 ≤ w a * T a Z := fun a => mul_nonneg (hw a).1 (hT0 a Z)
    have hj' : ∀ i : Fin N, 2 * d * n *
      ∑ a ∈ Finset.univ.filter (fun a => i ∈ support a), w a * T a Z ≤ S := by
      intro i
      have h := mul_le_mul_of_nonneg_left (hrow i) (show (0 : ℝ) ≤ 2 * d * n by positivity)
      have hp : 0 ≤ 2 * Real.exp 1 * m := by positivity
      dsimp [S]
      linarith
    have h := CoulombCutoff.sum_disjoint_ge Finset.univ (fun a => w a * T a Z)
      hnn support d hd (fun a _ => hcard a) n S hS le_rfl hj' n le_rfl
    have h1 : (S / 2)^n ≤ ∑ f : Fin n → ι,
        if good f then ∏ b, T (f b) Z else 0 := by
      refine h.trans ?_
      apply Finset.sum_le_sum
      intro f _
      by_cases hf : good f
      · have hc : (∀ b, f b ∈ (Finset.univ : Finset ι)) ∧
            (∀ b c : Fin n, b ≠ c → Disjoint (support (f b)) (support (f c))) :=
          ⟨fun _ => Finset.mem_univ _, hf⟩
        rw [ite_eq_left hc, ite_eq_left hf]
        exact Finset.prod_le_prod₀ (fun b _ => hnn _)
          (fun b _ => mul_le_of_le_one_left (hT0 _ _) (hw _).2)
      · have hc : ¬ ((∀ b, f b ∈ (Finset.univ : Finset ι)) ∧
            (∀ b c : Fin n, b ≠ c → Disjoint (support (f b)) (support (f c)))) :=
          fun h => hf h.2
        rw [ite_eq_right hc, ite_eq_right hf]
    have h2 : Real.exp 1 * m < S/2 := by
      have : 0 ≤ 2 * (n : ℝ) * d * J := by positivity
      dsimp [S]; linarith
    have h3 : (Real.exp 1 * m)^n < (S/2)^n :=
      pow_lt_pow_left₀ h2 (by positivity) (by omega)
    have hv : ENNReal.ofReal (∑ f : Fin n → ι,
        if good f then ∏ b, T (f b) Z else 0) = V Z := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl (fun f _ => ?_)
        split_ifs
        · exact ENNReal.ofReal_prod_of_nonneg (fun b _ => hT0 _ _)
        · simp
      · intro f _
        split_ifs
        · exact Finset.prod_nonneg (fun b _ => hT0 _ _)
        · exact le_rfl
    rw [← hv]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (h3.trans_le h1)
  let G := {Z | V Z ≤ ENNReal.ofReal ((Real.exp 1 * m)^n)}
  have hG : MeasurableSet G := measurableSet_le hVm measurable_const
  refine ⟨G, hG, ?_, ?_⟩
  · by_cases hz : m = 0
    · have hzero : ∫⁻ Z, V Z ∂P = 0 := by
        apply le_antisymm _ bot_le
        simpa [hz, Nat.ne_of_gt (by omega : 0 < n)] using hEV
      have hae := (lintegral_eq_zero_iff hVm).mp hzero
      have hg : ∀ᵐ Z ∂P, Z ∈ G := hae.mono (fun Z hZ => by simp [G, hZ])
      have : P Gᶜ = 0 := by rwa [ae_iff] at hg
      rw [this]; exact bot_le
    · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hz)
      have hpos : 0 < (Real.exp 1 * m)^n := by positivity
      have hsub : Gᶜ ⊆ {Z | ENNReal.ofReal ((Real.exp 1*m)^n) ≤ V Z} := by
        intro Z hZ
        change ¬ V Z ≤ ENNReal.ofReal ((Real.exp 1*m)^n) at hZ
        exact le_of_lt (lt_of_not_ge hZ)
      refine (measure_mono hsub).trans ?_
      have hM := meas_ge_le_lintegral_div (μ := P) hVm.aemeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top
      refine hM.trans ((ENNReal.div_le_div_right hEV _).trans ?_)
      rw [← ENNReal.ofReal_pow hm, ← ENNReal.ofReal_div_of_pos hpos]
      apply ENNReal.ofReal_le_ofReal
      rw [← div_pow, show m / (Real.exp 1 * m) = Real.exp (-1) by
        rw [Real.exp_neg]; field_simp]
      rw [← Real.exp_natCast_mul]
      ring_nf
      exact le_rfl
  · intro Z hZ w hw J hJ hrow
    by_contra! hbad
    exact (not_lt_of_ge hZ) (hdet Z w J hw hJ hrow hbad)

end ChaosF.Proofs
