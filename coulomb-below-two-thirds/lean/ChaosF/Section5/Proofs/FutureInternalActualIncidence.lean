module
public import ChaosF.Section5.Proofs.FutureInternalActualData

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S3
namespace FutureActualData
variable {E : Env} {N : ℕ} {I : Step N} {back : Bool} {Z : Config N}
variable {pad Cf cf r Λ : ℝ} {S₀ S : Finset (Fin N)}

noncomputable def visitKernel (E : Env) (I : Step N) (r : ℝ) (N : ℕ) : Phase→Phase→ℝ :=
  futureVisitMask E I.b (2*scTau N) r (20*logScale N^2) (scd N/scH N) (20*logScale N^2)

/-- Genuine future visits on the current target list imply the
tested occupation indicator. -/
theorem hit_mask (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S)
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hhit : hit E I back Z r i j) :
    visitKernel E I r N (I.path E back I.b (Z i)) (I.path E back I.b (Z j))=1 := by
  obtain ⟨hh,hτ,_,_,_,hhτ,_,hh1,_,_,_,_,_⟩ := future_step_scales N h.Nlarge
  have hl := mid_logScale_one_le N h.Nlarge
  let V := 20*logScale N^2
  have hV : 0<V := by unfold V; positivity
  have hrV : r≤V := h.hrh.trans (hh1.trans (by unfold V; nlinarith))
  have hroom : r/(4*V)≤scTau N := by
    have hV1 : 1≤V := by unfold V; nlinarith
    apply (div_le_iff₀ (by positivity : 0<4*V)).2
    have he := mul_le_mul_of_nonneg_left hV1 hτ.le
    nlinarith only [h.hrh,hhτ,he,hτ]
  have ht₀ : I.b∈paddedWindow E.T pad := by simpa using h.window 0 ⟨by linarith,by linarith⟩
  have hsm : max 1 Cf*(2*scTau N)≤1/21 :=
    (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _))).trans h.sm
  exact future_actual_hit_mask h.env ht₀ hτ h.window hsm h.hr hV hrV hroom _ _ (h.cap i hi j hj) (h.vel i hi j hj) hhit

set_option maxHeartbeats 600000 in
/-- Incidence bound for both actual tuple sets, with only the original
source-list near degrees and the retained target visit degrees. -/
theorem actual_incidence (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S)
    (L : ℝ) (hL : 0≤L) (hΛ : 0≤Λ)
    (hRow : ∀ i∈S,∑ j∈S.erase i,visitKernel E I r N (I.path E back I.b (Z i)) (I.path E back I.b (Z j))≤L) :
    (∀ i,((futureFirstSet S₀ S (near E I back Z) (hit E I back Z r)).filter (fun p=>i∈futureQuadSupport p)).card≤4*L*Λ^2) ∧
    ∀ dir : Bool,∀ i,((futureWedgeSet S₀ S (near E I back Z) (close E I back Z) (hit E I back Z r) dir).filter
      (fun p=>i∈futureQuadSupport p)).card≤4*L*Λ^2 := by
  let w := fun i=>I.path E back I.b (Z i)
  let J := futureMasked S (fun i j=>visitKernel E I r N (w i) (w j))
  let B := futureNearMask E I back Z S₀
  obtain ⟨hh,hτ,_,_,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N h.Nlarge
  have hbW : I.b∈paddedWindow E.T pad := by simpa using h.window 0 ⟨by linarith,by linarith⟩
  have hJf := future_visit_mask_facts h.env hbW (by positivity : 0≤2*scTau N) h.window r
    (20*logScale N^2) (scd N/scH N) (20*logScale N^2)
  obtain ⟨hJn,hJs,hJr⟩ := future_masked_facts S (fun i j=>visitKernel E I r N (w i) (w j))
    (fun i j=>(hJf.2.2.1 _ _).1) (fun i j=>hJf.2.1 _ _) L hL hRow
  obtain ⟨hBn,hBs,hBr⟩ := future_near_mask_facts I back Z S₀ Λ hΛ h.prices
  have hJ1 (i j : Fin N) (hi : i∈S) (hj : j∈S) (hij : i≠j) (hhit : hit E I back Z r i j) : 1≤J i j := by
    unfold J futureMasked
    rw [if_pos ⟨hi,hj,hij⟩]
    change 1≤visitKernel E I r N (I.path E back I.b (Z i)) (I.path E back I.b (Z j))
    rw [h.hit_mask i j hi hj hhit]
  have hB1 (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hij : i≠j) (hn : near E I back Z i j) : 1≤B i j := by
    unfold B futureNearMask
    rw [if_pos ⟨hi,hj,hij,hn⟩]
  constructor
  · apply future_internal_incidence J B _ false L Λ hL hΛ hJn hBn hJs hBs hJr hBr
    intro p hp
    obtain ⟨hi,hj,hij,hk,hik,hkl,hn,hhit⟩ := (future_first_set_mem _ _ _ _ _).mp hp
    refine ⟨hJ1 _ _ hi hj hij hhit,hB1 _ _ (h.sub hi) hk hik hn,?_⟩
    simpa only [Bool.false_eq_true,if_false,← hkl] using hB1 _ _ (h.sub hi) hk hik hn
  · intro dir
    apply future_internal_incidence J B _ dir L Λ hL hΛ hJn hBn hJs hBs hJr hBr
    intro p hp
    obtain ⟨hi,hj,hij,hk,hik,hl,hil,hkl,hn,hc,hhit⟩ := (future_wedge_set_mem _ _ _ _ _ _ _).mp hp
    refine ⟨hJ1 _ _ hi hj hij hhit,hB1 _ _ (h.sub hi) hk hik hn,?_⟩
    have hnear := h.close_near _ _ hc
    cases dir
    · exact hB1 _ _ (h.sub hi) hl hil hnear
    · exact hB1 _ _ hk hl hkl hnear
end FutureActualData
end ChaosF.Proofs
