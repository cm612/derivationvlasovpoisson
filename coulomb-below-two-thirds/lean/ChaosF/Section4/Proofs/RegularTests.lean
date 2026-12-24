module
public import ChaosF.Section4.Proofs.RegularFlightScales
public import ChaosF.Section4.Proofs.RegularSeeds
public import ChaosF.Section4.Proofs.RegularGraphExceptions
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section4.Proofs.FreeGroups
public import ChaosF.Section4.Proofs.TubeCount
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section4.Proofs.CappedTail
public import ChaosF.Section4.Proofs.PriceEventAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def RegularTests {N : ℕ} (Z : Config N) (C Ct : ℝ) (mt m₁ : ℕ) : Prop :=
  (∀ i,‖Z i‖≤(N:ℝ)^3) ∧
  (∑ i∈regularFast Z,(1+‖(Z i).2‖)≤C*likelihoodScale N) ∧
  (((univ : Finset (Fin N)).filter fun i=>m₁<(regGraphGroup (ChaosF.S4.flightGraph (50*scd N) (-scH N) (scH N) Z) i).card).card:ℝ)≤likelihoodScale N ∧
  ∃ D : Finset (Fin N), (D.card:ℝ)≤Ct*logScale N^mt*likelihoodScale N ∧
    ∀ x v : Pos, ‖x‖ ≤ 2 * N ^ 3 → ‖v‖ ≤ 2 * N ^ 3 → ∀ u₀ ∈ Set.Icc (-1 : ℝ) 1, ∀ l ∈ Set.Icc 0 (10 * scH N * logScale N ^ 2 / (logScale N ^ 2 + ‖v‖)),
      ((Dᶜ.filter fun j => ‖(Z j).2‖ ≤ logScale N ^ 2 ∧ ∃ u ∈ Set.Icc u₀ (u₀ + l), ‖(x + (u - u₀) • v) - ((Z j).1 + u • (Z j).2)‖ ≤ 20 * scd N).card : ℝ) ≤ Ct * logScale N ^ mt * (1 + N * scH N * scd N ^ 2)

set_option maxHeartbeats 600000 in
theorem regular_fixed_tests (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C Ct : ℝ,0<C ∧ 0<Ct ∧ ∃ mt m₁ N₀ : ℕ,∀ f,ChaosData T pad Cf cf f →
      ∀ N≥N₀,2≤N → ∀ t∈Icc 0 T,∃ G : Set (Config N),
        SampleGood (a+1) 1 (productLaw f t N) G ∧ ∀ Z∈G,RegularTests Z C Ct mt m₁ := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,1,one_pos,one_pos,0,0,0,fun f hf => (hCf hf.C_pos).elim⟩
  by_cases hcf : 0<cf
  swap
  · exact ⟨1,1,one_pos,one_pos,0,0,0,fun f hf => (hcf hf.c_pos).elim⟩
  obtain ⟨C,hC,n₁,hspeed⟩ := speed_tail_proof T pad Cf cf (a+6) (by linarith)
  obtain ⟨m₁,n₂,hfree⟩ := free_groups_proof T pad Cf cf (a+6) 0.001 (by linarith) (by norm_num)
  obtain ⟨Ct,hCt,mt,n₃,htube⟩ := tube_count_proof T pad Cf cf (a+6) (by linarith)
  obtain ⟨n₄,hbox⟩ := capped_phase_tail T pad Cf cf (a+5) hCf hcf (by linarith)
  obtain ⟨n₅,hsc⟩ := regular_flight_scales
  refine ⟨C,Ct,hC,hCt,mt,m₁,max n₁ (max n₂ (max n₃ (max n₄ n₅))),?_⟩
  intro f hf N hN hN2 t ht
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh : 0<scH N := by unfold scH powScale; positivity
  have hh1 : scH N≤1 := by unfold scH powScale; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hd : 0<scd N := by unfold scd powScale; positivity
  have hdN : (N:ℝ)^(-1:ℝ) ≤ scd N := by unfold scd powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  obtain ⟨h50,h50',_⟩ := hsc N (by omega) hN2
  have hdh : scd N ≤ scH N := by linarith
  obtain ⟨G₁,hG₁,hS₁⟩ := hspeed f hf N (by omega) hN2 t ht
  obtain ⟨G₂,hG₂,hS₂⟩ := hfree f hf N (by omega) hN2 t ht (scH N) (50*scd N) (by positivity) h50 hh1 h50'
  obtain ⟨G₃,hG₃,hS₃⟩ := htube f hf N (by omega) hN2 t ht (scH N) (scd N) hdN hdh hh1
  let G₄ : Set (Config N) := {Z | ∀ i,‖Z i‖≤(N:ℝ)^3}
  have hG₄ : SampleGood (a+6) 1 (productLaw f t N) G₄ := by simpa [G₄,show a+5+1=a+6 by ring] using hbox f hf N (by omega) hN2 t ht
  let Gs : Fin 5 → Set (Config N) := ![G₁,G₂,G₃,G₄,univ]
  have hGs (k : Fin 5) : SampleGood (a+1+5) 1 (productLaw f t N) (Gs k) := by
    rw [show a+1+5=a+6 by ring]
    fin_cases k
    · exact hG₁
    · exact hG₂
    · exact hG₃
    · exact hG₄
    · exact ⟨MeasurableSet.univ,by simp [Gs]⟩
  refine ⟨⋂ k,Gs k,price_five_events hN2 _ (a+1) Gs hGs,?_⟩
  intro Z hZ
  have hz (k : Fin 5) := Set.mem_iInter.mp hZ k
  refine ⟨(show Z∈G₄ from hz 3),hS₁ Z (hz 0),?_,hS₃ Z (hz 2)⟩
  have hg : ChaosF.S4.flightGraph (50*scd N) (-scH N) (scH N) Z=SimpleGraph.fromRel (fun i j=>freeEncounter (logScale N^2) (50*scd N) (-scH N) (scH N) (Z i) (Z j)) := rfl
  rw [hg]
  convert hS₂ Z (hz 1) using 2
  congr 1
  ext i
  simp only [mem_filter,Finset.mem_univ,true_and]
  apply iff_of_eq
  congr 1
  congr 1
  ext j
  simp [regGraphGroup]

theorem regular_grid_tests (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C Ct : ℝ,0<C ∧ 0<Ct ∧ ∃ mt m₁ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀,2≤N → Tested (N:=N) E a 16 fun Z te=>∀ j<nSteps (innerLen T N) te,
        RegularTests (Z (startOf (innerLen T N) j)) C Ct mt m₁ := by
  classical
  by_cases hT : 0<T
  swap
  · exact ⟨1,1,one_pos,one_pos,0,0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C,Ct,hC,hCt,mt,m₁,n₁,hfixed⟩ := regular_fixed_tests T pad Cf cf a ha
  obtain ⟨n₂,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge T
  obtain ⟨n₄,hpow⟩ := fdiff_poly_times_exp 16
  refine ⟨C,Ct,hC,hCt,mt,m₁,max 3 (max n₁ (max n₂ (max n₃ n₄))),?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3≤N := by omega
  have hTN : T≤(N:ℝ) := hn₃.trans (by exact_mod_cast (show n₃≤N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  let K := fdiffInnerGrid T N
  let t := fun k : (ℝ×ℕ)×Bool=>startOf (innerLen T N) k.1.2
  have htK (k : (ℝ×ℕ)×Bool) (hk : k∈K) : t k∈Icc 0 E.T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    have htime := fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
    exact ⟨htime.start,(htime.order.trans htime.stop).trans_eq hET.symm⟩
  have htest (k : (ℝ×ℕ)×Bool) (hk : k∈K) := hfixed E.f (hET ▸ hE.data) N (by omega) hN2 (t k) (hET ▸ htK k hk)
  let G := fun k=>if hk : k∈K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ×ℕ)×Bool) (hk : k∈K) : SampleGood (a+1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G; rw [dif_pos hk]; exact (Classical.choose_spec (htest k hk)).1
  obtain ⟨S,G',hS,hGtest,hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1) (hpow N (by omega) hN2) htK hG
  refine ⟨S,G',hS,hGtest,?_⟩
  intro te hte Z hZ hpass j hj
  let k := ((te,j),false)
  have hk : k∈K := fdiff_inner_grid_mem T hN2 hT hlen0 te (hET ▸ hte) j hj false
  have hle : t k≤te := ((lt_div_iff₀ hlen0).mp (Nat.lt_ceil.mp hj)).le
  have hz := hall te hte Z hZ hpass k hk hle
  unfold G at hz
  rw [dif_pos hk] at hz
  exact (Classical.choose_spec (htest k hk)).2 _ hz
end ChaosF.Proofs
