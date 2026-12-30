module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.BallVisitEdgeEnvelope
public import ChaosF.Section5.Proofs.CoefEnvelopeEvent

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5

noncomputable def centralEdgeZ {N : ℕ} (a : Fin N→Fin N→Phase) (ell tc : ℝ) (i k : Fin N) : ℝ :=
  if k∈edges a tc i then Real.sqrt (edgeD a ell i k) else 0

noncomputable def centralZEnvelope (E : Env) (N : ℕ) (Cf CM t ell tc : ℝ) (x y : Phase) : ℝ :=
  min 1 ((coefEnvelope E N Cf CM t x y)^2/(ell*tc))

/-- A sharp first moment of the thresholded edge amplitude follows
from the second moment, not the full uncapped first moment. -/
theorem central_z_pointwise {N : ℕ} {a : Fin N→Fin N→Phase} {ell tc : ℝ}
    (hell : 0<ell) (htc : 0<tc) (U : Fin N→Fin N→ℝ) (hU : ∀ i k,‖a i k‖≤U i k)
    (i k : Fin N) : 0≤centralEdgeZ a ell tc i k ∧
      centralEdgeZ a ell tc i k≤min 1 (U i k^2/(ell*tc)) := by
  have hUn : 0≤U i k := (norm_nonneg _).trans (hU i k)
  unfold centralEdgeZ
  split
  · rename_i hk
    have ht : tc<‖a i k‖ := (Finset.mem_filter.mp hk).2
    have hD : 0≤edgeD a ell i k := by unfold edgeD; positivity
    refine ⟨Real.sqrt_nonneg _,le_min ?_ ?_⟩
    · exact (Real.sqrt_le_sqrt (show edgeD a ell i k≤1 from min_le_left _ _)).trans_eq Real.sqrt_one
    · have hz : Real.sqrt (edgeD a ell i k)≤‖a i k‖/ell := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨div_nonneg (norm_nonneg _) hell.le,?_⟩
        rw [div_pow]
        exact min_le_right _ _
      refine hz.trans ?_
      apply (div_le_div_iff₀ hell (by positivity)).mpr
      have hh := mul_le_mul (hU i k) (ht.le.trans (hU i k)) htc.le hUn
      nlinarith only [mul_le_mul_of_nonneg_right hh hell.le]
  · exact ⟨le_rfl,le_min zero_le_one (by positivity)⟩

set_option maxHeartbeats 650000 in
theorem central_z_envelope (T pad Cf cf CM : ℝ) (hpad : 0<pad) (hCf : 0<Cf) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ I : Step N,I.Inner→I.InTime T→∀ back,∀ M : Phase→Phase→Phase,IsRecv CM M→
        ∀ ell tc : ℝ,0<ell→0<tc→
          let B := centralZEnvelope E N Cf CM I.b ell tc
          Measurable (Function.uncurry B) ∧ (∀ x y,0≤B x y ∧ B x y≤1) ∧ (∀ x y,B x y=B y x) ∧
          (∀ x,∫ y,B x y ∂markLaw E.f I.b≤C*logScale N^3*charge N^2*scH N/(ell*tc)) ∧
          ∀ w : Config N,∀ i k,0≤centralEdgeZ (coefA I E back M w) ell tc i k ∧
            centralEdgeZ (coefA I E back M w) ell tc i k≤B (w i) (w k) := by
  obtain ⟨C₀,hC₀,N₀,h₀⟩ := coef_abs_moment T pad Cf cf hpad hCf
  let c := max 1 CM
  have hc : 0<c := zero_lt_one.trans_le (le_max_left _ _)
  let C := c^2*C₀
  refine ⟨C,by positivity,N₀,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM ell tc hell htc B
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
  have hb (x y : Phase) : 0≤B x y ∧ B x y≤1 :=
    ⟨le_min zero_le_one (div_nonneg (sq_nonneg _) (by positivity)),min_le_left _ _⟩
  refine ⟨?_,hb,?_,?_,?_⟩
  · change Measurable (fun z : Phase×Phase=>min 1 ((c*U z.1 z.2)^2/(ell*tc)))
    exact measurable_const.min (((measurable_const.mul hUm).pow_const 2).div_const _)
  · intro x y
    change min 1 ((c*U x y)^2/(ell*tc))=min 1 ((c*U y x)^2/(ell*tc))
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
    have heq (y : Phase) : (c*U x y)^2/(ell*tc)=(c^2/(ell*tc))*U x y^2 := by ring
    calc
      _ ≤ ∫ y,(c^2/(ell*tc))*U x y^2 ∂μ := integral_mono_of_nonneg
        (ae_of_all _ fun y=>(hb x y).1) (hUi.const_mul _)
        (ae_of_all _ fun y=>by change B x y≤(c^2/(ell*tc))*U x y^2; rw [←heq]; exact min_le_right _ _)
      _ = (c^2/(ell*tc))*∫ y,U x y^2 ∂μ := integral_const_mul _ _
      _ ≤ (c^2/(ell*tc))*(C₀*logScale N^3*charge N^2*scH N) :=
        mul_le_mul_of_nonneg_left (hUmom x) (by positivity)
      _ = _ := by dsimp [C]; ring
  · intro w i k
    let a := coefA I E back M w
    have hdom (i k : Fin N) : ‖a i k‖≤c*U (w i) (w k) := by
      by_cases hk : k=i
      · simp [a,coefA,hk]
        exact mul_nonneg hc.le (hU _ _).1
      · rw [show a i k=M (w i) (endImp I E back (w i) (w k)) by simp [a,coefA,hk]]
        have he := coef_abs_dominates hE hN I ht' hhI hε hpadI back (w i) (w k)
        rw [hI.1] at he
        exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left he hc.le))
    exact central_z_pointwise hell htc (fun i k=>c*U (w i) (w k)) hdom i k

end ChaosF.Proofs
