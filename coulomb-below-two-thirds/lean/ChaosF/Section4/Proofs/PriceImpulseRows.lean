module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PriceImpulseGrid
public import ChaosF.Section4.Proofs.CappedSelection

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Common deletion for the capped price majorant, controlling every
bounded centre, not just the retained ones. -/
theorem price_impulse_rows (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧
        ∀ Z∈G, ∃ D : Finset (Fin N), (D.card:ℝ)≤5*logScale N*likelihoodScale N ∧
        ∀ z : Phase, ‖z‖≤(N:ℝ)^3 →
          ∑ j∈Dᶜ,priceImpulseCap I E back z (Z j)≤C*logScale N^2*Omega (E.ε N) I.h N := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  let g0 : TubeIndex := ((fun _ => 0,fun _ => 0),0)
  obtain ⟨n₁,hsmall⟩ := ratio_small_steps (1+Cf) (by linarith)
  obtain ⟨n₂,hselect⟩ := capped_grid_selection g0 a ha 98
  let K := 128*(256*coarseMassK Cf cf+8)
  have hK : 0≤K := by unfold K; have hc := coarseMassK_nonneg Cf cf hCf.le; positivity
  let C := 8*(1+5*(100+2*Real.exp (a+3)*K))
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,max n₁ n₂,?_⟩
  intro E hE hT N hN hN2 I hI ht back
  have ht' : I.InTime E.T := hT.symm ▸ ht
  have hsm : (1+Cf)*I.h≤1/2 := (hsmall N (by omega) hN2 I hI).1.trans (by norm_num)
  obtain ⟨hh,hh1,_,_,_⟩ := miss_step_scales I hN2 hI
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  have hs := miss_padded hE ht' (miss_from_mem ht' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs).1
  let Ω := Omega (E.ε N) I.h N
  have hΩ : 1≤Ω := by unfold Ω Omega; exact le_add_of_nonneg_right (Real.rpow_nonneg (by unfold charge likelihoodScale; positivity) _)
  have hΩ0 : 0<Ω := by linarith
  let W := fun g : TubeIndex => fun z => priceImpulseCap I E back (tubeIntercept N g,tubeVelocity N g) z/Ω
  let M := K*logScale N*charge N*I.h^2/Ω
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  have hM : 0≤M := by unfold M charge; positivity
  obtain ⟨hm,hcap,hsym,hmean⟩ := price_impulse_cap_mean I E hE ht' hN2 hI back
  obtain ⟨G,hG,hZG⟩ := hselect N (by omega) hN2 μ (tubeGrid N) (tube_grid_card N hN2) W
    (fun g => (hm.comp (show Measurable (fun z : Phase => ((tubeIntercept N g,tubeVelocity N g),z)) from measurable_const.prodMk measurable_id)).div_const _)
    (fun g z => ⟨div_nonneg (hcap _ _).1 hΩ0.le,(div_le_one hΩ0).mpr (hcap _ _).2⟩)
    M hM (fun g => by
      unfold W
      simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul' (inv_nonneg.mpr hΩ0.le)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hb := hmean (tubeIntercept N g,tubeVelocity N g)
      change _ ≤ ENNReal.ofReal (K*logScale N*charge N*I.h^2) at hb
      refine (mul_le_mul' hb le_rfl).trans_eq ?_
      rw [←ENNReal.ofReal_mul (show 0≤K*logScale N*charge N*I.h^2 by unfold charge; positivity)]
      rfl)
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨D,hD,hrow⟩ := hZG Z hZ
  refine ⟨D,hD,?_⟩
  intro z hz
  obtain ⟨g,hg,hdom⟩ := price_grid_compare I E hE ht' hN2 hI hsm back z hz
  have hrow' := hrow g hg
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hMbound : (N:ℝ)*M≤K*logScale N := by
    have he : (N:ℝ)*M=K*logScale N*(I.h^2/Ω) := by unfold M charge; field_simp
    rw [he]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hΩ0).mpr (by nlinarith))
  have hrow'' : ∑ j∈Dᶜ,W g (Z j)≤1+5*logScale N*((100+2*Real.exp (a+3)*K)*logScale N) := by
    refine hrow'.trans ?_
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := mul_le_mul_of_nonneg_left hMbound (show 0≤2*Real.exp (a+3) by positivity)
    norm_num
    calc
      _ = 98*logScale N+2*Real.exp (a+3)*((N:ℝ)*M)+2 := by ring
      _ ≤ 98*logScale N+2*Real.exp (a+3)*(K*logScale N)+2 := add_le_add (add_le_add le_rfl hh) le_rfl
      _ ≤ _ := by nlinarith
  calc
    _ ≤ ∑ j∈Dᶜ,8*priceImpulseCap I E back (tubeIntercept N g,tubeVelocity N g) (Z j) := sum_le_sum fun j _ => hdom (Z j)
    _ = 8*Ω*(∑ j∈Dᶜ,W g (Z j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold W
      field_simp
    _ ≤ 8*Ω*(1+5*logScale N*((100+2*Real.exp (a+3)*K)*logScale N)) := mul_le_mul_of_nonneg_left hrow'' (by positivity)
    _ ≤ C*logScale N^2*Ω := by
      unfold C
      nlinarith [mul_le_mul_of_nonneg_right hL2 hΩ0.le]
end ChaosF.Proofs
