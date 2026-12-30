module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.BallVisitCentralScales
public import ChaosF.Section5.Proofs.CoefAbsMoment
public import ChaosF.Section5.Proofs.CoefLists

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

/-- The actual truncated edge-square array, with the original sources
rather than a double-deleted graph. -/
noncomputable def ballVisitEdge {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ)
    (i k : Fin N) : ℝ :=
  if k∈edges a tc i then edgeD a ell i k else 0

/-- Symmetric bounded envelope for the possibly asymmetric received
edge-square coefficients. -/
noncomputable def ballVisitEnvelope (E : Env) (N : ℕ) (Cf CM t ell : ℝ)
    (x y : Phase) : ℝ := min 1 ((max 1 CM*coefAbsImpulse E N Cf (scH N) t x y/ell)^2)

set_option maxHeartbeats 650000 in
theorem ball_visit_edge_envelope (T pad Cf cf CM : ℝ) (hpad : 0<pad) (hCf : 0<Cf) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ I : Step N,I.Inner→I.InTime T→∀ back,∀ M : Phase→Phase→Phase,IsRecv CM M→
        ∀ ell tc : ℝ,0<ell→
          let B := ballVisitEnvelope E N Cf CM I.b ell
          Measurable (Function.uncurry B) ∧ (∀ x y,0≤B x y ∧ B x y≤1) ∧ (∀ x y,B x y=B y x) ∧
          (∀ x,∫ y,B x y ∂(markLaw E.f I.b)≤C*logScale N^3*charge N^2*scH N/ell^2) ∧
          ∀ w : Config N,∀ i k,ballVisitEdge (coefA I E back M w) ell tc i k≤B (w i) (w k) := by
  obtain ⟨C₀,hC₀,N₀,h₀⟩ := coef_abs_moment T pad Cf cf hpad hCf
  let c := max 1 CM
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  let C := c^2*C₀
  refine ⟨C,by positivity,N₀,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM ell tc hell B
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨hhpad,hUm,hUb,hUmom⟩ := h₀ E hE hET N hNN hN I.b htT
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hhI : 0<I.h := hI.1.symm ▸ hh
  have hpadI : I.h<pad := hI.1.symm ▸ hhpad
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have ht' : I.InTime E.T := hET.symm ▸ ht
  let U := coefAbsImpulse E N Cf (scH N) I.b
  have hU (x y : Phase) : 0≤U x y ∧ U x y=U y x := hUb x y
  have hb (x y : Phase) : 0≤B x y ∧ B x y≤1 := ⟨le_min zero_le_one (sq_nonneg _),min_le_left _ _⟩
  refine ⟨?_,hb,?_,?_,?_⟩
  · change Measurable (fun z : Phase×Phase=>min 1 ((c*U z.1 z.2/ell)^2))
    exact measurable_const.min (((measurable_const.mul hUm).div_const _).pow_const 2)
  · intro x y
    change min 1 ((c*U x y/ell)^2)=min 1 ((c*U y x/ell)^2)
    rw [(hU x y).2]
  · intro x
    have hbW : I.b∈paddedWindow E.T pad := dns_stop_padded hE.data.toDensData (hET.symm ▸ htT)
    have haW : I.b-scH N∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order],by linarith [ht.stop,hE.data.pad_pos,hET]⟩
    let μ := markLaw E.f I.b
    haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hbW).1
    have hUi : Integrable (fun y=>U x y^2) μ := by
      have hmeas : Measurable (U x) := by
        change Measurable (Function.uncurry U) at hUm
        exact Measurable.comp (f:=fun y : Phase=>(x,y)) hUm (measurable_const.prodMk measurable_id)
      have hbound (y : Phase) := coef_abs_bound hE hε hh hbW haW x y
      exact visit_integrable_bounded μ _ (hmeas.pow_const 2) _ (fun y=>⟨sq_nonneg _,pow_le_pow_left₀ (hU x y).1 (hbound y).2 2⟩)
    have heq (y : Phase) : (c*U x y/ell)^2=(c^2/ell^2)*U x y^2 := by field_simp
    calc
      _ ≤ ∫ y,(c^2/ell^2)*U x y^2 ∂μ := integral_mono_of_nonneg
        (ae_of_all _ fun y=>(hb x y).1) (hUi.const_mul _)
        (ae_of_all _ fun y=>by change B x y≤(c^2/ell^2)*U x y^2; rw [←heq]; exact min_le_right _ _)
      _ = (c^2/ell^2)*∫ y,U x y^2 ∂μ := integral_const_mul _ _
      _ ≤ (c^2/ell^2)*(C₀*logScale N^3*charge N^2*scH N) :=
        mul_le_mul_of_nonneg_left (hUmom x) (by positivity)
      _ = _ := by dsimp [C]; ring
  · intro w i k
    let a := coefA I E back M w
    have hdom : ‖a i k‖≤c*U (w i) (w k) := by
      by_cases hk : k=i
      · simp [a,coefA,hk]
        exact mul_nonneg hc.le (hU _ _).1
      · rw [show a i k=M (w i) (endImp I E back (w i) (w k)) by simp [a,coefA,hk]]
        have he := coef_abs_dominates hE hN I ht' hhI hε hpadI back (w i) (w k)
        rw [hI.1] at he
        exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left he hc.le))
    change ballVisitEdge a ell tc i k≤B (w i) (w k)
    unfold ballVisitEdge
    split
    · change min 1 (‖a i k‖^2/ell^2)≤min 1 ((c*U (w i) (w k)/ell)^2)
      rw [←div_pow]
      exact min_le_min le_rfl (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hell.le)
        (div_le_div_of_nonneg_right hdom hell.le) 2)
    · exact (hb _ _).1

/-- Retained receiving rows use *all* their sources, but the bound on
columns uses all possible source anchors, including omitted ones. -/
theorem ball_visit_edge_rows {N : ℕ} {a : Fin N→Fin N→Phase} {ell tc ts : ℝ} (hct : ts≤tc)
    (S : Finset (Fin N)) (E : Fin N→Fin N→ℝ)
    (hE : ∀ i k,ballVisitEdge a ell tc i k≤E i k) (hEs : ∀ i k,E i k=E k i)
    (hEn : ∀ i k,0≤E i k) {L₁ L₂ : ℝ}
    (hDegree : ∀ i∈S,((Finset.univ.filter (fun k=>ts<‖a i k‖ ∨ ts<‖a k i‖)).card:ℝ)≤L₁)
    (hColumn : ∀ k,∑ i∈S.erase k,E k i≤L₂) :
    (∀ i∈S,∑ k,ballVisitEdge a ell tc i k≤L₁) ∧
      ∀ k,∑ i∈S,ballVisitEdge a ell tc i k≤L₂ := by
  refine ⟨?_,?_⟩
  · intro i hi
    unfold ballVisitEdge
    rw [←Finset.sum_filter]
    have heq : Finset.univ.filter (fun k=>k∈edges a tc i)=edges a tc i := by ext k; simp
    rw [heq]
    calc
      (∑ k∈edges a tc i,edgeD a ell i k) ≤ ∑ _k∈edges a tc i,(1:ℝ) := Finset.sum_le_sum fun k _=>by unfold edgeD; exact min_le_left _ _
      _ = ((edges a tc i).card:ℝ) := by simp
      _ ≤ ((Finset.univ.filter (fun k=>ts<‖a i k‖ ∨ ts<‖a k i‖)).card:ℝ) := by
        exact_mod_cast Finset.card_le_card (show edges a tc i⊆_ from fun k hk=>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (hct.trans_lt (Finset.mem_filter.mp hk).2)⟩)
      _ ≤ _ := hDegree i hi
  · intro k
    have hzero : ballVisitEdge a ell tc k k=0 := by simp [ballVisitEdge,edges]
    have he : (∑ i∈S,ballVisitEdge a ell tc i k)=∑ i∈S.erase k,ballVisitEdge a ell tc i k := by
      by_cases hk : k∈S
      · rw [←Finset.sum_erase_add S _ hk,hzero,add_zero]
      · rw [Finset.erase_eq_of_notMem hk]
    rw [he]
    exact (Finset.sum_le_sum fun i _=> (hE i k).trans_eq (hEs i k)).trans (hColumn k)

end ChaosF.Proofs
