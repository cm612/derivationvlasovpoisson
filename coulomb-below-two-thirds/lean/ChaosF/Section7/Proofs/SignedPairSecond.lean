module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedImpulseSecond
public import ChaosF.Section7.Proofs.SignedNearFar

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory ChaosF.Proofs S6
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- The actual two-component forward impulse has the same dyadic second
moment as its positive scalar envelope. We integrate the majorant over
the nominal step, so no lower bound on the actual step length is needed. -/
theorem signed_kernel_second_of_two_time {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (U : Pos → Pos)
    (hU : ∀ x, ‖U x‖ ≤ ‖outForce χ F.E.ζ (F.E.ε N) (rr L) x‖) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {B u₀ : ℝ} (hB : 0 ≤ B)
    (h₂ : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow F.E.T pad → s ∈ paddedWindow F.E.T pad →
      0 < s-t → s-t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (F.E.f t)
        {w' | ‖w.1-w'.1‖ ≤ y ∧ ‖(F.E.φ s t w).1-(F.E.φ s t w').1‖ ≤ r} ≤
          ENNReal.ofReal (B*min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3))) :
      ∀ (Λ : ℝ), L.Ok F Λ → L.I.a ∈ paddedWindow F.E.T pad →
      L.I.a+L.I.h ∈ paddedWindow F.E.T pad →
      0 < F.E.ε N → 0 < rr L → rr L ≤ 1 → rr L ≤ L.I.h →
      L.I.h ≤ u₀ → L.I.h ≤ 1 → ∀ z : Phase,
      ∫ z', ‖signedKernelImpulse F L U z z'‖^2 ∂(RepulsiveChaos.markLaw F.E.f L.I.a) ≤
        (2*(1+18432*B))*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3 := by
  let a := L.I.a
  let b := L.I.b
  let c := L.I.a+L.I.h
  let q := charge N
  let d := rr L
  have hq : 0 ≤ q := by unfold q charge; positivity
  let C := 2*(1+18432*B)
  have hM := signed_dyadic_envelope_square_explicit h.env.data h.env.flow hB h₂ (d:=d) (q:=q)
  intro Λ hL ha hc hε hd hd1 hdh hlen hlen1 z
  have hh : 0 < L.I.h := hd.trans_le hdh
  have hca : a < c := by dsimp [c,a]; linarith
  have hca' : c-a = L.I.h := by dsimp [c,a]; ring
  have hbc : b ≤ c := by dsimp [b,c]; linarith [hL.len]
  have hab : a ≤ b := hL.order
  have hc₀ : 0 < c-a := sub_pos.mpr hca
  obtain ⟨K,hK,hS⟩ := hM hd hd1 hq ha ha hc hca (by rwa [hca'])
    (by rwa [hca']) (by rwa [hca']) z
  let A := fun (t : ℝ) (z' : Phase) => iq_Ac K F.E.φ a a c z z' t
  let G := fun (z' : Phase) => q*((c-a)+∫ t in Ioc a c, A t z')
  have hAm : Measurable (fun p : ℝ × Phase => A p.1 p.2) :=
    iq_Ac_meas h.env.flow ha ha hc hca.le z
  have hAt (z' : Phase) : Measurable (fun u : ℝ => A u z') := by
    change Measurable ((fun p : ℝ × Phase => A p.1 p.2) ∘ fun u : ℝ => (u,z'))
    exact hAm.comp (measurable_id.prodMk measurable_const)
  have hAM (u z') : A u z' ≤ ∑ k ∈ Finset.range K, (4:ℝ)^(k+1) := iq_Ac_le K F.E.φ a a c z z' u
  have hA0 (u z') : 0 ≤ A u z' := iq_Ac_nonneg K F.E.φ a a c z z' u
  have hbnd (z' : Phase) : ‖signedKernelImpulse F L U z z'‖ ≤ G z' := by
    let W := fun t => q*(1+A t z')
    have hWm : Measurable W :=
      (measurable_const.add (hAm.comp (measurable_id.prodMk measurable_const))).const_mul q
    have hWi : IntegrableOn W (Ioc a c) :=
      ic_intOn_Ioc hWm a c (q*(1+∑ k ∈ Finset.range K, (4:ℝ)^(k+1))) (fun u => by
        rw [abs_of_nonneg (mul_nonneg hq (by linarith [hA0 u z']))]
        exact mul_le_mul_of_nonneg_left (by linarith [hAM u z']) hq)
    have hWab : IntervalIntegrable W volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (hWi.mono_set (Ioc_subset_Ioc le_rfl hbc))
    have hf (u : ℝ) (hu : u∈Ioc a c) :
      ‖q • U ((F.E.φ u a z).1-(F.E.φ u a z').1)‖ ≤ W u := by
      refine le_trans ?_ (iq_row_dom hχ h.env.cut hε hd hK hq hu)
      simp only [norm_smul,Real.norm_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (hU _) hq
    have hcap : ‖signedKernelImpulse F L U z z'‖ ≤ ∫ u in a..b, W u := by
      let K₁ := fun u => q • U ((F.E.φ u a z).1-(F.E.φ u a z').1)
      let w := fun u => (b-u)/L.I.h
      have hg : 0 ≤ ∫ u in a..b, W u := intervalIntegral.integral_nonneg hab
        (fun u hu => mul_nonneg hq (by linarith [hA0 u z']))
      change ‖((∫ u in a..b, w u • K₁ u),∫ u in a..b, K₁ u)‖ ≤ _
      rw [norm_prod_le_iff]
      constructor
      · have he (u) (hu : u∈Ioc a b) : ‖w u • K₁ u‖ ≤ W u := by
          have hw₀ : 0 ≤ w u := div_nonneg (sub_nonneg.mpr hu.2) hh.le
          have hw₁ : w u ≤ 1 := (div_le_one hh).mpr (by dsimp [w,a,b] at *; linarith [hu.1,hL.len])
          rw [norm_smul,Real.norm_of_nonneg hw₀]
          exact (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans
            (hf u (Ioc_subset_Ioc le_rfl hbc hu))
        simpa only [abs_of_nonneg hg] using intervalIntegral.norm_integral_le_abs_of_norm_le
          ((ae_restrict_iff' measurableSet_uIoc).mpr
            (ae_of_all _ fun u hu => he u (by simpa only [uIoc_of_le hab] using hu))) hWab
      · simpa only [abs_of_nonneg hg] using intervalIntegral.norm_integral_le_abs_of_norm_le
          ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun u hu => hf u
            (Ioc_subset_Ioc le_rfl hbc (by simpa only [uIoc_of_le hab] using hu)))) hWab
    refine hcap.trans ?_
    rw [intervalIntegral.integral_of_le hab]
    refine (setIntegral_mono_set hWi (ae_of_all _ fun u => mul_nonneg hq
      (by linarith [hA0 u z'])) (ae_of_all _ fun _ hu => Ioc_subset_Ioc le_rfl hbc hu)).trans_eq ?_
    have hAi : IntegrableOn (fun u => A u z') (Ioc a c) :=
      ic_intOn_Ioc (hAm.comp (measurable_id.prodMk measurable_const)) a c _
        (fun u => by
          change |A u z'| ≤ ∑ k ∈ Finset.range K, (4:ℝ)^(k+1)
          rw [abs_of_nonneg (hA0 u z')]
          exact hAM u z')
    unfold W G
    rw [integral_const_mul,integral_add (integrable_const _) hAi,integral_const]
    simp [Measure.real,Real.volume_Ioc,hca.le]
  let μ := RepulsiveChaos.markLaw F.E.f L.I.a
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData _ ha).1
  have hYm : Measurable (fun z' => ∫ u in Ioc a c, A u z') := iq_Y_meas hAm
  have hGm : Measurable G := (measurable_const.add hYm).const_mul q
  have hg (z' : Phase) : (0 ≤ ∫ u in Ioc a c, A u z') ∧
      (∫ u in Ioc a c, A u z') ≤ (c-a)*∑ k ∈ Finset.range K, (4:ℝ)^(k+1) := by
    exact iq_Y_bounds hca.le (hAt z') (fun u => hAM u z') (fun u => hA0 u z')
  have hGi : Integrable (fun z' => (G z')^2) μ := by
    apply Integrable.of_bound (hGm.pow_const 2).aestronglyMeasurable
      ((q*((c-a)+(c-a)*∑ k ∈ Finset.range K, (4:ℝ)^(k+1)))^2)
    apply ae_of_all
    intro z'
    have hn : 0 ≤ G z' := mul_nonneg hq (add_nonneg hc₀.le (hg z').1)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hn (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hg z').2) hq) 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hGi
    (ae_of_all _ fun z' => pow_le_pow_left₀ (norm_nonneg _) (hbnd z') 2)).trans ?_
  change (∫ z', (G z')^2 ∂μ) ≤ _
  change (∫ z', (q*((c-a) + ∫ u in Ioc a c, A u z'))^2 ∂μ) ≤
    C*q^2*(c-a)*(1+|Real.log d|)^3 at hS
  simpa only [G,q,d,hca'] using hS

/-- The two-time estimate can be chosen uniformly in every datum,
configuration size, and restart. -/
theorem signed_kernel_second_uniform (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (hχ : RepulsiveChaos.RadialCutoff χ) (U : Pos → Pos),
      (∀ x, ‖U x‖ ≤ ‖outForce χ F.E.ζ (F.E.ε N) (rr L) x‖) →
      ∀ (P : Prof) (Bs : ℕ → ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      (Λ : ℝ), L.Ok F Λ → L.I.a∈paddedWindow F.E.T pad →
      L.I.a+L.I.h∈paddedWindow F.E.T pad →
      0 < F.E.ε N → 0 < rr L → rr L ≤ 1 → rr L ≤ L.I.h →
      L.I.h ≤ u₀ → L.I.h ≤ 1 → ∀ z : Phase,
      ∫ z', ‖signedKernelImpulse F L U z z'‖^2 ∂(RepulsiveChaos.markLaw F.E.f L.I.a) ≤
        C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3 := by
  obtain ⟨B,u₀,hB,hu₀,hTM⟩ := dns_two_time_mass T pad Cf cf
  refine ⟨2*(1+18432*B),u₀,by positivity,hu₀,?_⟩
  intro F N L χ hχ U hU P Bs h
  rw [←h.time] at hTM
  have htr : ∀ t∈paddedWindow F.E.T pad, ∀ s∈paddedWindow F.E.T pad,
      (CoulombCutoff.initialMeasure (F.E.f t)).map (F.E.φ s t) =
        CoulombCutoff.initialMeasure (F.E.f s) :=
    fun t ht s hs => im_map h.env.data h.env.flow hs ht
  apply signed_kernel_second_of_two_time L χ hχ U hU P Bs T pad Cf cf h hB.le
  intro t s w y r ht hs hst hsu hy hr
  exact hTM F.E.f h.env.data F.E.φ h.env.flow htr t ht s hs hst hsu w y r hy hr

/-- Pointwise existential form, with the same global choices. -/
theorem signed_kernel_second {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (U : Pos → Pos)
    (hU : ∀ x, ‖U x‖ ≤ ‖outForce χ F.E.ζ (F.E.ε N) (rr L) x‖) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ (Λ : ℝ), L.Ok F Λ → L.I.a ∈ paddedWindow F.E.T pad →
      L.I.a+L.I.h ∈ paddedWindow F.E.T pad →
      0 < F.E.ε N → 0 < rr L → rr L ≤ 1 → rr L ≤ L.I.h →
      L.I.h ≤ u₀ → L.I.h ≤ 1 → ∀ z : Phase,
      ∫ z', ‖signedKernelImpulse F L U z z'‖^2 ∂(RepulsiveChaos.markLaw F.E.f L.I.a) ≤
        C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3 := by
  obtain ⟨C,u₀,hC,hu₀,hVar⟩ := signed_kernel_second_uniform T pad Cf cf
  exact ⟨C,u₀,hC,hu₀,hVar L χ hχ U hU P Bs h⟩

/-- The original forward pair impulse, without any additional cutoff. -/
theorem signed_pair_second {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ (Λ : ℝ), L.Ok F Λ → L.I.a ∈ paddedWindow F.E.T pad →
      L.I.a+L.I.h ∈ paddedWindow F.E.T pad →
      0 < F.E.ε N → 0 < rr L → rr L ≤ 1 → rr L ≤ L.I.h →
      L.I.h ≤ u₀ → L.I.h ≤ 1 → ∀ z : Phase,
      ∫ z', ‖signedPairImpulse F L χ z z'‖^2 ∂(RepulsiveChaos.markLaw F.E.f L.I.a) ≤
        C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3 :=
  signed_kernel_second L χ hχ _ (fun _ => le_rfl) P Bs T pad Cf cf h

end ChaosF.S7
