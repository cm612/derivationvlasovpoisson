module
public import ChaosF.Section6.Proofs.CurrentSignedVisitKernel
public import ChaosF.Section6.Proofs.CoarsePositiveTests
public import ChaosF.Section6.Proofs.CurrentRowCaps

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- One current pair has at most 56 J_* weight, independently of the
step duration and without a lower speed assumption. -/
theorem currentJ_cap {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) (hsmall : Cf*scTau N^2≤1/8) (z z' : Phase) :
    currentJ F L 7 z z'≤56*jStar N := by
  let i : Fin N := ⟨0,by have := hF.two; omega⟩
  let j : Fin N := ⟨1,by have := hF.two; omega⟩
  have hij : j≠i := by intro hh; have := congrArg Fin.val hh; contradiction
  let Z : Config N := fun k=>if k=i then z else z'
  have hi : Z i=z := if_pos rfl
  have hj : Z j=z' := if_neg hij
  obtain ⟨_,hc⟩ := current_signed_visit_time_cap F L Z i j P Bs T pad Cf cf Λ hF hL hpad hsmall
  have hJ : currentJ F L 7 z z'=F.Jw L.I.a Z 7 (Icc L.I.a L.I.b) i j := by rw [currentJ_eq,hi,hj]
  rw [hJ]
  unfold Pred.Jw
  have hr : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  calc
    _ ≤ charge N*scRho N/scRf N^3*(56*scRf N) := mul_le_mul_of_nonneg_left hc (by unfold charge scRho powScale; positivity)
    _ = _ := by unfold jStar; field_simp [hr.ne']

/-- The sharp current-interval first moment event. Its expectation
has h, not τ, and the exception term pays the row allowance. -/
theorem currentJ_pair_event {F : Pred} {N : ℕ} (L : Restart N) (a : ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) (hsmall : Cf*scTau N^2≤1/8) (ha : 0<a)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0≤K)
    (hμ : μ≤ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a) :
    ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>μ) G ∧
      ∀ Zh∈G,∀ (S : Finset (Fin N)) (LJ : ℝ),0≤LJ→
        (∀ i∈S,∑ j∈S.erase i,currentJ F L 7 (Zh i) (Zh j)≤LJ)→
        ∑ i∈S,∑ j∈S.erase i,currentJ F L 7 (Zh i) (Zh j)≤
          2*Real.exp 1*(K*coarseMassK Cf cf*7^3)*(N:ℝ)*L.I.h*scRho N+
          8*(a+1)*likelihoodScale N*LJ := by
  let f := currentJ F L 7
  let μJ := (K*coarseMassK Cf cf*7^3)*charge N*L.I.h*scRho N
  have hh : 0≤L.I.h := (sub_nonneg.mpr hL.order).trans hL.len
  have hD : CoarseKernelData μ f (56*jStar N) μJ := by
    refine ⟨currentJ_meas L 7 P Bs T pad Cf cf hF hpad Λ hL,?_,?_,?_,?_⟩
    · unfold jStar charge scRf scRho powScale
      positivity
    · have := coarseMassK_nonneg Cf cf hF.env.data.C_pos.le
      unfold μJ charge scRho powScale
      positivity
    · intro x y
      exact ⟨currentJ_nonneg F L 7 x y,currentJ_cap L P Bs T pad Cf cf Λ hF hL hpad hsmall x y⟩
    · intro x
      exact currentJ_mean L 7 P Bs T pad Cf cf hF Λ hL (by norm_num) μ K hK hμ x
  obtain ⟨G,hG,hP,hG'⟩ := coarse_chain_event μ N 1 hF.two a ha (fun _ => f)
    (fun _ => hD.meas) (fun _ => 56*jStar N) (fun _ => μJ)
    (fun _ => hD.bpos) (fun _ => hD.mpos) (fun _ => hD.cap) (fun _ => hD.mean)
  refine ⟨G,⟨hG,by simpa only [one_mul] using hP⟩,?_⟩
  intro Zh hZh S LJ hLJ hr
  let J := fun i j=>f (Zh i) (Zh j)
  let U := coarseMask S S J
  have hsym : ∀ i j,J i j=J j i := fun i j=>currentJ_symm F L 7 (Zh i) (Zh j)
  have hrow := coarseMask_row S S J LJ hLJ hr
  have hcol := coarseMask_col S S J LJ hLJ (fun i hi=>by simp_rw [hsym _ i]; exact hr i hi)
  have hh' := hG' Zh hZh (fun _=>U) (fun _ i j=>coarseMask_bounds S S J (fun i j=>(hD.cap _ _).1) i j)
    (fun _=>LJ) (fun _=>hLJ) (fun _=>hrow) (fun _=>hcol)
  rw [coarseMask_pair] at hh'
  simp only [Fin.prod_univ_one,Nat.reduceAdd,Nat.cast_ofNat] at hh'
  have hq : (N:ℝ)*charge N=1 := mul_inv_cancel₀ (by exact_mod_cast (show N≠0 by have := hF.two; omega))
  have he : (N:ℝ)^2*μJ=(K*coarseMassK Cf cf*7^3)*(N:ℝ)*L.I.h*scRho N := by
    unfold μJ
    rw [show (N:ℝ)^2*((K*coarseMassK Cf cf*7^3)*charge N*L.I.h*scRho N)=
      (K*coarseMassK Cf cf*7^3)*(N:ℝ)*((N:ℝ)*charge N)*L.I.h*scRho N by ring,hq]
    ring
  rw [he] at hh'
  exact hh'.trans_eq (by norm_num; ring)

end ChaosF.Proofs
