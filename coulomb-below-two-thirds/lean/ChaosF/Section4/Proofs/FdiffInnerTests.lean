module
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section4.Proofs.PriceTimesImpulse
public import ChaosF.Section4.Proofs.FarSquareRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def FdiffTests {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (Z : Config N)
    (Cl : ℝ) (ml : ℕ) (Cf : ℝ) (mf : ℕ) (Cp : ℝ) (mp : ℕ) : Prop :=
    (∀ S : Finset (Fin N),
      (∀ i∈S,∑ j∈S.erase i,I.Bker E back I.d (Z i) (Z j)≤Cl*logScale N^ml*(charge N/I.d^3)) →
      ∑ i∈S,(∑ j∈S.erase i,I.Bker E back (dPlus I.h N) (Z i) (Z j))^2≤Cf*logScale N^mf*N) ∧
    ∃ (D : Finset (Fin N)) (s : Fin N → Fin N → ℝ),
        (D.card : ℝ) ≤ Cp * logScale N ^ mp * likelihoodScale N ∧
        (∀ i j, ∀ t ∈ Icc I.a I.b, ‖I.extImp E χ I.d back Z ((Finset.univ.erase i).erase j) t i‖ ≤ s i j) ∧
        ∑ i ∈ Dᶜ, ∑ j ∈ (Dᶜ.erase i).filter (fun j => I.near E back (Z i) (Z j) ∧ I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N ∧
            I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) ≤ Omega (E.ε N) I.h N),
          I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) * (s i j + charge N * I.h) ≤ Cp * logScale N ^ mp * (I.h * CPlus (E.ε N) I.h I.d N)

theorem fdiff_tests_same {N : ℕ} (I I' : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool)
    (Z : Config N) (Cl : ℝ) (ml : ℕ) (C₁ : ℝ) (m₁ : ℕ) (C₂ : ℝ) (m₂ : ℕ)
    (ha : I.a=I'.a) (hb : I.b=I'.b) (hh : I.h=I'.h) (hd : I.d=I'.d) :
    FdiffTests I E χ back Z Cl ml C₁ m₁ C₂ m₂=FdiffTests I' E χ back Z Cl ml C₁ m₁ C₂ m₂ := by
  cases I with | mk a b h d J P =>
    cases I' with | mk a' b' h' d' J' P' =>
      dsimp only at ha hb hh hd
      subst a' b' h' d'
      unfold FdiffTests Step.Bker Step.extImp Step.near Step.pb Step.pu Step.pr Step.path Step.from'
      rfl

set_option maxHeartbeats 600000 in
/-- The two product tests on every inner step and both launch directions.
Only deterministic times in the observation/step grid are used. -/
theorem fdiff_inner_tests (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0<a)
    (Cl : ℝ) (ml : ℕ) :
    ∃ C₁ C₂ : ℝ,0<C₁ ∧ 0<C₂ ∧ ∃ m₁ m₂ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀,2≤N → Tested (N:=N) E a 16 fun Z te =>
        ∀ (RunData : Run N) (j : ℕ),j<nSteps (innerLen T N) te → ∀ back,
          FdiffTests (RunData.inner E Z te j) E χ back (Z ((RunData.inner E Z te j).from' back)) Cl ml C₁ m₁ C₂ m₂ := by
  classical
  by_cases hT : 0<T
  swap
  · exact ⟨1,1,one_pos,one_pos,0,0,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C₁,hC₁,m₁,n₁,hFar⟩ := far_square_rows_proof T pad Cf cf (a+2) (by linarith) Cl ml
  obtain ⟨C₂,hC₂,m₂,n₂,hPrice⟩ := price_times_impulse_proof χ hχ T pad Cf cf (a+2) (by linarith)
  obtain ⟨n₃,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₄,hn₄⟩ := exists_nat_ge T
  obtain ⟨n₅,hpow⟩ := fdiff_poly_times_exp 16
  refine ⟨C₁,C₂,hC₁,hC₂,m₁,m₂,max 3 (max n₁ (max n₂ (max n₃ (max n₄ n₅)))),?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3≤N := by omega
  have hTN : T≤(N:ℝ) := hn₄.trans (by exact_mod_cast (show n₄≤N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  let K := fdiffInnerGrid T N
  let J := fun k : (ℝ×ℕ)×Bool=>fdiffCanon T N k.1.1 k.1.2
  let t := fun k : (ℝ×ℕ)×Bool=>(J k).from' k.2
  have hJ (k : (ℝ×ℕ)×Bool) (hk : k∈K) : (J k).InTime T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    exact fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
  have hInner (k : (ℝ×ℕ)×Bool) : (J k).Inner := ⟨rfl,rfl⟩
  have htest (k : (ℝ×ℕ)×Bool) (hk : k∈K) : ∃ G : Set (Config N),
      SampleGood (a+1) 1 (productLaw E.f (t k) N) G ∧
      ∀ Z∈G,FdiffTests (J k) E χ k.2 Z Cl ml C₁ m₁ C₂ m₂ := by
    obtain ⟨G₁,hG₁,ht₁⟩ := hFar E hE hET N (by omega) hN2 (J k) (hInner k) (hJ k hk) k.2
    obtain ⟨G₂,hG₂,ht₂⟩ := hPrice E hE hET N (by omega) hN2 (J k) (hInner k) (hJ k hk) k.2
    refine ⟨G₁∩G₂,⟨hG₁.1.inter hG₂.1,?_⟩,fun Z hZ=>⟨ht₁ Z hZ.1,ht₂ Z hZ.2⟩⟩
    rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add hG₁.2 hG₂.2).trans ?_)
    have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
    simpa only [one_mul] using confidence_two (a:=a+1) (a':=a+2) (by linarith) hp
  let G := fun k=>if hk : k∈K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ×ℕ)×Bool) (hk : k∈K) : SampleGood (a+1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G
    rw [dif_pos hk]
    exact (Classical.choose_spec (htest k hk)).1
  have hG' (k : (ℝ×ℕ)×Bool) (hk : k∈K) (Z : Config N) (hZ : Z∈G k) :
      FdiffTests (J k) E χ k.2 Z Cl ml C₁ m₁ C₂ m₂ := by
    unfold G at hZ
    rw [dif_pos hk] at hZ
    exact (Classical.choose_spec (htest k hk)).2 Z hZ
  have htK (k : (ℝ×ℕ)×Bool) (hk : k∈K) : t k∈Icc 0 E.T :=
    hET.symm ▸ (price_step_ends (hJ k hk) k.2).1
  obtain ⟨S,G',hS,hGtest,hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1)
    (hpow N (by omega) hN2) htK hG
  refine ⟨S,G',hS,hGtest,?_⟩
  intro te hte Z hZ hpass RunData j hj back
  have hte' : te∈obsMesh T N := hET ▸ hte
  let k := ((te,j),back)
  have hk : k∈K := fdiff_inner_grid_mem T hN2 hT hlen0 te hte' j hj back
  have ht' : t k≤te := by
    have hb : (J k).b≤te := min_le_right _ _
    have ha : (J k).a≤(J k).b := (hJ k hk).order
    cases back <;> simp [t,k,Step.from'] <;> linarith
  have hpass' := hall te hte Z hZ hpass k hk ht'
  have hgood := hG' k hk (Z (t k)) hpass'
  -- J and the physical step agree on a,b,h,d; test predicates do not inspect the omissions.
  have heq : t k=(RunData.inner E Z te j).from' back := by
    unfold t J k
    rw [←hET]
    rfl
  rw [heq] at hgood
  have hEq := fdiff_tests_same (J k) (RunData.inner E Z te j) E χ back (Z ((RunData.inner E Z te j).from' back)) Cl ml C₁ m₁ C₂ m₂
    (by unfold J k; rw [←hET]; rfl) (by unfold J k; rw [←hET]; rfl) rfl rfl
  exact hEq ▸ hgood
end ChaosF.Proofs
