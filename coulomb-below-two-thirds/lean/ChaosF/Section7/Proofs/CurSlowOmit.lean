module
public import ChaosF.Section5.Proofs.VisitGramOmit
public import ChaosF.Section5.Proofs.CentralDiagPairApply
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section7.Proofs.CurDeleteHeavy

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Small conditional mass suffices for an uncapped pair sum after
deletion. Apply the tuple test to the normalized capped kernel;
each remaining heavy receiver costs at least one in this budget. -/
theorem cur_small_mass_omit {α : Type} [MeasurableSpace α]
    (a : ℝ) (ha : 0<a) :
    ∃ B : ℝ, 0<B ∧ ∃ k N₀ : ℕ, ∀ N≥N₀, 2≤N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (H : α→α→ℝ) (s M : ℝ),
      0<s → 0≤M → Measurable (Function.uncurry H) →
      (∀ x y,H x y=H y x) → (∀ x y,0≤H x y ∧ H x y≤M) →
      (∀ x,∫ y,H x y ∂μ≤s*likelihoodScale N/(N:ℝ)^2) →
      ∃ G : Set (Fin N→α),MeasurableSet G ∧
        (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
        ∀ Z∈G,∃ D : Finset (Fin N),
          (D.card:ℝ)≤B*logScale N^k*likelihoodScale N ∧
          (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,H (Z i) (Z j))≤s*(B*logScale N^k*likelihoodScale N) := by
  classical
  obtain ⟨Co,hCo,k,No,ho⟩ := visit_gram_omit (α:=α) (a+1) 1 (by positivity) one_pos
  let C := 2*Real.exp 1+16*(a+2)*Co
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨Co+C,by positivity,k,No,?_⟩
  intro N hN h2 μ _ H s M hs hM hHm hHs hHb hmean
  let p := likelihoodScale N
  let L := logScale N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hpN : p≤(N:ℝ) := by
    unfold p likelihoodScale
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (show 100315*eta≤1 by norm_num [eta])
  have hL : 1≤L := mid_logScale_one_le N h2
  have hLk : 1≤L^k := one_le_pow₀ hL
  let U := fun x y=>min 1 (H x y/s)
  have hUm : Measurable (Function.uncurry U) := measurable_const.min (hHm.div_const _)
  have hUs (x y : α) : U x y=U y x := by dsimp [U]; rw [hHs]
  have hUb (x y : α) : 0≤U x y ∧ U x y≤1 := ⟨le_min zero_le_one (div_nonneg (hHb _ _).1 hs.le),min_le_left _ _⟩
  have hUr (x : α) : ∫ y,U x y ∂μ≤p/(N:ℝ)^2 := by
    have hI := visit_integrable_bounded μ (H x) (hHm.comp (measurable_const.prodMk measurable_id)) M (hHb x)
    calc
      _ ≤ ∫ y,H x y/s ∂μ := integral_mono_of_nonneg
        (ae_of_all _ fun y=>(hUb x y).1) (hI.div_const s) (ae_of_all _ fun y=>min_le_right _ _)
      _ = (∫ y,H x y ∂μ)/s := integral_div _ _
      _ ≤ (s*p/(N:ℝ)^2)/s := div_le_div_of_nonneg_right (hmean x) hs.le
      _ = _ := by field_simp
  obtain ⟨Go,hGom,hGop,hGo⟩ := ho N hN h2 μ U 1 one_pos hUm hUs hUb
    (fun x=>(hUr x).trans (by
      rw [one_mul]
      calc
        p/(N:ℝ)^2≤(N:ℝ)/(N:ℝ)^2 := div_le_div_of_nonneg_right hpN (sq_nonneg _)
        _ = _ := by field_simp))
  let n := ⌈(a+1)*p⌉₊
  have hnA : (a+1)*p≤(n:ℝ) := Nat.le_ceil _
  have hn1' : 1≤n := by
    have hh : (1:ℝ)≤n := (show (1:ℝ)≤(a+1)*p by nlinarith [mul_nonneg ha.le (zero_le_one.trans hp)]).trans hnA
    exact_mod_cast hh
  have hnB : (n:ℝ)≤(a+2)*p := by
    have hh := Nat.ceil_lt_add_one (show 0≤(a+1)*p by positivity)
    nlinarith only [hh,hp]
  obtain ⟨Gt,hGtm,hGtp,hGt⟩ := coef_pair_budget μ U 1 (p/(N:ℝ)^2) zero_le_one (by positivity) hUm hUb hUr N n hn1'
  have hGtp' : (Measure.pi fun _ : Fin N=>μ) Gtᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) :=
    hGtp.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hnA])))
  refine ⟨Go∩Gt,hGom.inter hGtm,?_,?_⟩
  · rw [compl_inter]
    exact (measure_union_le Goᶜ Gtᶜ).trans ((add_le_add hGop hGtp').trans (confidence_two le_rfl hp))
  · intro Z hZ
    obtain ⟨D,hD,hrow,_⟩ := hGo Z hZ.1
    have hrow' (i : Fin N) : ∑ j∈Dᶜ.erase i,U (Z i) (Z j)≤2*Co*L^k :=
      (hrow i).trans_eq (by ring)
    have htest := central_diag_pair_apply Z U U (fun x y=>⟨(hUb x y).1,le_rfl⟩) hUs Dᶜ
      (show 0≤2*Co*L^k by positivity) hrow' ((N:ℝ)^2*(p/(N:ℝ)^2)) n (hGt Z hZ.2)
    rw [show (N:ℝ)^2*(p/(N:ℝ)^2)=p by field_simp] at htest
    have hsum : (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,U (Z i) (Z j))≤C*L^k*p := by
      have ht := mul_le_mul_of_nonneg_right hnB (show 0≤8*(2*Co*L^k) by positivity)
      have ht' := le_mul_of_one_le_right (show 0≤2*Real.exp 1*p by positivity) hLk
      dsimp [C]
      nlinarith only [htest,ht,ht']
    obtain ⟨E,_,hE,hfinal⟩ := cur_delete_heavy (fun i j=>H (Z i) (Z j)) (fun i j=>(hHb _ _).1) D s (C*L^k*p) hs hsum
    refine ⟨E,?_,?_⟩
    · change (E.card:ℝ)≤(Co+C)*L^k*p
      change (D.card:ℝ)≤Co*L^k*p at hD
      exact hE.trans ((add_le_add hD (le_refl (C*L^k*p))).trans_eq (by ring))
    · refine hfinal.trans (mul_le_mul_of_nonneg_left ?_ hs.le)
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show C≤Co+C by linarith) (show 0≤L^k by positivity)) (zero_le_one.trans hp)
      exact h

end ChaosF.Proofs
