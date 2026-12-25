module
public import ChaosF.Section4.Proofs.ContactBlockRates
public import ChaosF.Section4.Proofs.ContactStepArithmetic
public import ChaosF.Section4.Proofs.ContactCatalogue
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section4.Proofs.TubeCount

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical S4
set_option backward.isDefEq.respectTransparency false

def ContactDBallTest {N : ℕ} (Z : Config N) (C : ℝ) (m : ℕ) : Prop :=
  ∃ Del : Finset (Fin N),(Del.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
    ∀ x v : Pos,‖x‖≤2*(N:ℝ)^3→‖v‖≤2*(N:ℝ)^3→
      ∀ u₀∈Set.Icc (-1:ℝ) 1,∀ l∈Set.Icc 0 (10*scD N*logScale N^2/(logScale N^2+‖v‖)),
      ((Delᶜ.filter fun i=>‖(Z i).2‖≤logScale N^2 ∧
        ∃ u∈Set.Icc u₀ (u₀+l),‖x+(u-u₀)•v-((Z i).1+u•(Z i).2)‖≤20*scD N).card:ℝ)
        ≤2*C*logScale N^m

theorem contact_Dball_fixed (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ f,ChaosData T pad Cf cf f →∀ N≥N₀,2≤N →
      ∀ u∈Set.Icc 0 T,∃ G : Set (Config N),SampleGood a 1 (productLaw f u N) G ∧
        ∀ Z∈G,ContactDBallTest Z C m := by
  obtain ⟨C,hC,m,N₀,hTube⟩ := tube_count_proof T pad Cf cf a ha
  refine ⟨C,hC,m,N₀,fun f hf N hN hN2 u hu=>?_⟩
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hD : scD N=(N:ℝ)^(-(1/3:ℝ)) := rfl
  have hrlo : (N:ℝ)^(-1:ℝ) ≤ scD N := by rw [hD]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hrh : scD N ≤ scD N := le_rfl
  have hh1 : scD N≤1 := by rw [hD]; exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hpow : (N:ℝ)*scD N*(scD N)^2≤1 := by
    apply le_of_eq
    rw [hD]
    calc
      (N:ℝ)*(N:ℝ)^(-(1/3:ℝ))*((N:ℝ)^(-(1/3:ℝ)))^2 = (N:ℝ)^(1:ℝ)*(N:ℝ)^(-(1/3:ℝ))*((N:ℝ)^(-(1/3:ℝ)))^2 := by rw [Real.rpow_one]
      _ = (N:ℝ)^(0:ℝ) := by rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,←Real.rpow_add hn0,←Real.rpow_add hn0]; congr 1; norm_num
      _ = 1 := by simp
  obtain ⟨G,hG,h⟩ := hTube f hf N hN hN2 u hu (scD N) (scD N) hrlo hrh hh1
  refine ⟨G,hG,fun Z hZ=>?_⟩
  obtain ⟨Del,hDel,hT⟩ := h Z hZ
  refine ⟨Del,hDel,fun x v hx hv u₀ hu₀ l hl=>?_⟩
  have ht := hT x v hx hv u₀ hu₀ l hl
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hpow 1) (mul_nonneg hC.le (pow_nonneg (by linarith [mid_logScale_one_le N hN2]) _))).trans_eq (by ring))

/-- The D-ball tube test is sampled only at deterministic inner-step
launches, independent of the run and of all selected contacts. -/
theorem contact_Dball_grid (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
      Tested (N:=N) E a 3 (fun Z te=>∀ j<nSteps (innerLen T N) te,
        ContactDBallTest (Z (startOf (innerLen T N) j)) C m) := by
  classical
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,1,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C,hC,m,n₁,hfixed⟩ := contact_Dball_fixed T pad Cf cf a ha
  obtain ⟨n₂,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge T
  refine ⟨C,hC,m,max 3 (max n₁ (max n₂ n₃)),?_⟩
  intro E hE hET N hN hN2
  have hTN : T≤N := hn₃.trans (by exact_mod_cast (show n₃≤N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N/2).trans_le hlen.1
  let 𝒯 := (Finset.range (nSteps (innerLen T N) T)).image (startOf (innerLen T N))
  have htime (s : ℝ) (hs : s∈𝒯) : s∈Set.Icc 0 T := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    have hj' := Finset.mem_range.mp hj
    have hlt := (Nat.lt_ceil).mp hj'
    refine ⟨by unfold startOf; exact mul_nonneg (Nat.cast_nonneg _) hl.le,?_⟩
    unfold startOf
    exact ((lt_div_iff₀ hl).mp hlt).le
  have htest (s : ℝ) (hs : s∈𝒯) := hfixed E.f (hET ▸ hE.data) N (by omega) hN2 s (htime s hs)
  choose G hG hGs using htest
  let G' : ℝ→Set (Config N) := fun s=>if hs:s∈𝒯 then G s hs else univ
  refine ⟨𝒯,G',?_ ,?_ ,?_⟩
  · have hc : 𝒯.card≤nSteps (innerLen T N) T := card_image_le.trans_eq (card_range _)
    exact (by exact_mod_cast hc : (𝒯.card:ℝ)≤_).trans (fdiff_nSteps_bound T N (by omega) hT hTN hlen.1)
  · intro s hs
    rw [hET]
    refine ⟨htime s hs,?_⟩
    unfold G'; rw [dif_pos hs]; exact hG s hs
  · intro te hte Z hZ hPass j hj
    have hte' := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te (hET ▸ hte))
    have hjT : j<nSteps (innerLen T N) T :=
      hj.trans_le (Nat.ceil_mono (div_le_div_of_nonneg_right hte'.2 hl.le))
    have hs : startOf (innerLen T N) j ∈ 𝒯 := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hjT,rfl⟩
    have hst : startOf (innerLen T N) j ≤ te := ((lt_div_iff₀ hl).mp ((Nat.lt_ceil).mp hj)).le
    have h := hPass _ hs hst
    unfold G' at h
    rw [dif_pos hs] at h
    exact hGs _ hs _ h

end ChaosF.Proofs
