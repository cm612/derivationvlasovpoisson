module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.CappedGrid
public import ChaosF.Section4.Proofs.CappedSelection
public import ChaosF.Section4.Proofs.CappedTail

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Frozen S4.capped_kernel_rows, including the rows from discarded centres. -/
theorem capped_kernel_rows_proof (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T → ∀ N : ℕ, N₀≤N → 2≤N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z∈G, ∃ D : Finset (Fin N),
        (D.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧ ∀ i, ∑ l∈Dᶜ.erase i, min 1 (I.Bker E back I.d (Z i) (Z l))≤C*logScale N^m := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0<cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE => (hcf hE.data.c_pos).elim⟩
  obtain ⟨n₁,hsmall⟩ := ratio_small_steps (1+Cf) (by linarith)
  obtain ⟨n₂,htail⟩ := capped_phase_tail T pad Cf cf a hCf hcf ha
  let g0 : TubeIndex := ((fun _ => 0,fun _ => 0),0)
  obtain ⟨n₃,hselect⟩ := capped_grid_selection g0 (a+1) (by linarith) 98
  let K := 256*coarseMassK Cf cf+8
  have hK : 0≤K := by unfold K; linarith [coarseMassK_nonneg Cf cf hCf.le]
  let C := 8*(1+5*(100+2*Real.exp (a+4)*K))
  have hC : 5≤C := by unfold C; nlinarith [mul_nonneg (Real.exp_pos (a+4)).le hK]
  refine ⟨C,by linarith,2,max n₁ (max n₂ n₃),?_⟩
  intro E hE hT N hN hN2 I hI ht back
  have ht' : I.InTime E.T := hT.symm ▸ ht
  have hs : I.from' back∈Set.Icc 0 T := by
    have h := miss_from_mem ht back
    exact ⟨ht.start.trans h.1,h.2.trans ht.stop⟩
  have hs' := miss_padded hE ht' (miss_from_mem ht' back)
  have hsm : (1+Cf)*I.h≤1/2 := (hsmall N (by omega) hN2 I hI).1.trans (by norm_num)
  let μ := RepulsiveChaos.markLaw E.f (I.from' back)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData (I.from' back) hs').1
  let W := fun g : TubeIndex => cappedB I E back (tubeIntercept N g,tubeVelocity N g)
  let M := K*logScale N*charge N
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN2; exact hL
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hM : 0≤M := by unfold M charge; positivity
  have hmean (g : TubeIndex) := capped_B_mean I E hE ht' hN2 hI back (tubeIntercept N g,tubeVelocity N g)
  obtain ⟨G,hG,hZG⟩ := hselect N (by omega) hN2 μ (tubeGrid N) (tube_grid_card N hN2) W
    (fun g => (hmean g).1) (fun g z => (hmean g).2.1 z) M hM (fun g => (hmean g).2.2)
  let H := {Z : Config N | ∀ i, ‖Z i‖≤(N:ℝ)^3}
  have hH := htail E.f (hT ▸ hE.data) N (by omega) hN2 (I.from' back) hs
  have hG' : SampleGood (a+1) 1 (productLaw E.f (I.from' back) N) G := hG
  refine ⟨G∩H,⟨hG'.1.inter hH.1,?_⟩,?_⟩
  · rw [Set.compl_inter,one_mul]
    refine (measure_union_le _ _).trans ?_
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N))+ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := by
        exact add_le_add (by simpa only [one_mul] using hG'.2) (by simpa only [one_mul] using hH.2)
      _ = ENNReal.ofReal (2*Real.exp (-(a+1)*likelihoodScale N)) := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h2 : (2:ℝ)≤Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
        have h := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(a+1)*likelihoodScale N)).le
        rw [←Real.exp_add] at h
        convert h using 1 <;> ring)
  intro Z hZ
  obtain ⟨D,hD,hrow⟩ := hZG Z hZ.1
  refine ⟨D,hD.trans ?_,?_⟩
  · have h1 : 5*logScale N≤C*logScale N^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  intro i
  obtain ⟨g,hg,hdom⟩ := capped_grid_compare I E hE ht' hN2 hI hsm back (Z i) (hZ.2 i)
  have hrow' := hrow g hg
  have hfactor : (N:ℝ)*M=K*logScale N := by unfold M charge; field_simp
  have hrow'' : ∑ l∈Dᶜ,W g (Z l)≤1+5*logScale N*(98*logScale N+2*Real.exp (a+4)*K*logScale N+2) := by
    refine hrow'.trans_eq ?_
    rw [show a+1+3=a+4 by ring]
    rw [show (2*Real.exp (a+4)*(N:ℝ)*M)=2*Real.exp (a+4)*((N:ℝ)*M) by ring,hfactor]
    ring
  have hrow_small : 8*(1+5*logScale N*(98*logScale N+2*Real.exp (a+4)*K*logScale N+2))≤C*logScale N^2 := by
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hL (show 0≤logScale N by linarith)]
  calc
    _ ≤ ∑ l∈Dᶜ.erase i,8*W g (Z l) := sum_le_sum fun l _ => hdom (Z l)
    _ ≤ ∑ l∈Dᶜ,8*W g (Z l) := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun l _ _ => mul_nonneg (by norm_num) ((hmean g).2.1 _).1)
    _ = 8*(∑ l∈Dᶜ,W g (Z l)) := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hrow'' (by norm_num)).trans hrow_small
end ChaosF.Proofs
