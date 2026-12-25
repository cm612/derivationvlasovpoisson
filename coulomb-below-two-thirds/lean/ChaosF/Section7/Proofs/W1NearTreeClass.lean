module
public import ChaosF.Section7.Proofs.W1NearTupleMass
public import ChaosF.Section7.Proofs.TasmBase

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The fine offset of slot 1 does not move either of the other two
tree visits, even when the past radius is below R. -/
def w1NearTreeQ (F : Pred) (N : ℕ) (s a b y u v w : ℝ) (c : Fin 4) (x : Fin 4→Phase) : Prop :=
  (∀ k,‖(x k).2‖≤logScale N^2) ∧
  w1NearPast F s F.α (F.α+scTau N) y u (x 0) (x 2) ∧
  w1NearPast F s a b v w (x c) (x 3)

theorem w1_near_treeQ_meas_generic {Ω : Type*} [MeasurableSpace Ω] (A : Set Ω) (hA : MeasurableSet A)
    (p q : Ω→Ω→Prop) (hp : MeasurableSet {x : Ω×Ω | p x.1 x.2})
    (hq : MeasurableSet {x : Ω×Ω | q x.1 x.2}) (c : Fin 4) :
    MeasurableSet {x : Fin 4→Ω | (∀ k,x k∈A) ∧ p (x 0) (x 2) ∧ q (x c) (x 3)} := by
  have h₁ : MeasurableSet {x : Fin 4→Ω | ∀ k,x k∈A} := by
    have hEq : {x : Fin 4→Ω | ∀ k,x k∈A}=⋂ k,{x : Fin 4→Ω | x k∈A} := by ext x; simp
    rw [hEq]
    exact MeasurableSet.iInter fun k=>hA.preimage (measurable_pi_apply k)
  have m02 : Measurable (fun x : Fin 4→Ω=>(x 0,x 2)) := (measurable_pi_apply (0:Fin 4)).prodMk (measurable_pi_apply 2)
  have mc3 : Measurable (fun x : Fin 4→Ω=>(x c,x 3)) := (measurable_pi_apply c).prodMk (measurable_pi_apply 3)
  exact h₁.inter ((hp.preimage m02).inter (hq.preimage mc3))

private theorem w1_near_tree_scale_eq (Ct Cm L N τ R z A B D : ℝ) (hR : R≠0) :
    Ct*((z/R)^2*(Cm*L^2*(N^4*(τ*R^2)*A*B)))*D =
      (Ct*Cm)*L^2*(N^4*(τ*z^2)*A*B)*D := by
  field_simp <;> ring

set_option maxHeartbeats 800000 in
/-- The sparse four-label test with a finite dyadic catalogue. The
weight of the fine shell is supplied only after the count. -/
theorem w1_near_tree_class (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0<κ) (ha : 0<a) (q₀ : ℕ) (C₀ : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.I.a∈Icc F.α F.θ→
      L.I.a≤L.I.b→L.I.b≤L.T'→L.T'≤F.θ→
      ∀ (ι : Type) [Fintype ι],(Fintype.card ι:ℝ)≤(N:ℝ)^q₀→
      (Fintype.card ι:ℝ)≤C₀*(Real.log N)^m₀→
      ∀ (c : ι→Fin 4) (t₁ t₂ y u v w : ι→ℝ),
      (∀ e,c e=0∨c e=2)→
      (∀ e,F.α≤t₁ e ∧ t₁ e≤t₂ e ∧ t₂ e≤F.α+scTau N ∧
        0<y e ∧ 0<u e ∧ y e≤scTau N*u e ∧ 0<v e ∧ 0<w e ∧ v e≤(t₂ e-t₁ e)*w e)→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
      ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
        ∀ e,∀ z∈shells F.E N,∀ S : Finset (Fin 4→Fin N),
          (∀ x∈S,∀ i,x i∉O)→
          (∀ x∈S,Function.Injective x ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (x 0) (x 1) ∧
            w1NearTreeQ F N (L.I.from' back) (t₁ e) (t₂ e) (y e) (u e) (v e) (w e) (c e) (fun k=>Z (x k)))→
          ∀ D : ℕ,(∀ k,(S.filter fun x=>∃ i,x i=k).card≤D)→
          (S.card:ℝ)≤C*logScale N^2*((N:ℝ)^4*(scTau N*z^2)*
            (scTau N*(y e)^2*(u e*min 1 (u e^3)))*
            ((t₂ e-t₁ e)*(v e)^2*(w e*min 1 (w e^3))))*D := by
  obtain ⟨Ct,hCt,m,N₁,hclass⟩ := tcl_class P hP Bs T pad Cf cf κ hκ 2 a ha q₀ C₀ m₀
  obtain ⟨Cm,hCm,N₂,hMass⟩ := w1_near_tree_mass P hP Bs T pad Cf cf
  obtain ⟨N₃,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄,hsmall⟩ := pth_work_scales Cf
  let C := Ct*(Cm+1)
  refine ⟨C,by unfold C; positivity,m,N₁+N₂+N₃+N₄+3,?_⟩
  intro F N L back hN hF ha₁ hab hbl hT ι _ hι hιlog c t₁ t₂ y u v w hc hpar
  let s := L.I.from' back
  let Q := fun e=>w1NearTreeQ F N s (t₁ e) (t₂ e) (y e) (u e) (v e) (w e) (c e)
  let M := fun e=>Cm*logScale N^2*((N:ℝ)^4*(scTau N*scRf N^2)*
            (scTau N*(y e)^2*(u e*min 1 (u e^3)))*
            ((t₂ e-t₁ e)*(v e)^2*(w e*min 1 (w e^3))))
  have hτpad := (hpad F N s (by omega) hF).1
  have hCf := hF.env.data.C_pos
  have hCτ : Cf*scTau N≤1/4 := by
    have H := (hsmall N (by omega) hF.two).1
    have hB : scBf N≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
    have hr : 0≤scRf N/scTau N := by unfold scRf scTau powScale; positivity
    linarith
  have hL : 1≤logScale N := mid_logScale_one_le N hF.two
  have hτ₀ : 0≤scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR₀ : 0≤scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hW (t : ℝ) (ht : t∈Icc F.α (F.α+scTau N)) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hF.env.data.pad_pos,ht.1],by linarith [hF.ok.order,hF.ok.stop,hF.env.data.pad_pos,hτpad,ht.2]⟩
  have hs : s∈paddedWindow F.E.T pad := hW s ⟨hF.mem.1,by linarith [hF.mem.2,hF.ok.length]⟩
  have hQ (e : ι) : MeasurableSet {x | Q e x} ∧
      (∀ x (ξ : Pos),‖ξ‖≤3→Q e x→Q e (Function.update x 1 ((x 1).1+scRf N • ξ,(x 1).2))) ∧
      0≤M e ∧
      (N:ℝ≥0∞)^4*(Measure.pi fun _ : Fin 4=>RepulsiveChaos.markLaw F.E.f s)
        {x | Q e x ∧ scBf N/4≤‖(F.E.φ F.α s (x 0)-F.E.φ F.α s (x 1)).2‖ ∧
          ∃ t∈Icc F.α F.θ,L.I.b-scRf N/scBf N≤t ∧ t≤L.T'+scRf N/scBf N ∧
            ‖(F.E.φ t s (x 0)-F.E.φ t s (x 1)).1‖≤20*scRf N}≤ENNReal.ofReal (M e) := by
    obtain ⟨ht₁,ht₁₂,ht₂,hy,hu,hyu,hv,hw,hvw⟩ := hpar e
    have hI : Icc (t₁ e) (t₂ e)⊆paddedWindow F.E.T pad := fun t ht=>hW t ⟨ht₁.trans ht.1,ht.2.trans ht₂⟩
    have h₁ := mkt_visit_meas hF.env.flow hs F.α (F.α+scTau N) (y e) (u e) (fun t ht=>hW t ht)
    have h₂ := mkt_visit_meas hF.env.flow hs (t₁ e) (t₂ e) (v e) (w e) hI
    let A : Set Phase := {x | ‖x.2‖≤logScale N^2}
    have hA : MeasurableSet A := measurableSet_le continuous_snd.norm.measurable measurable_const
    let th := w1NearPast F s F.α (F.α+scTau N) (y e) (u e)
    let pa := w1NearPast F s (t₁ e) (t₂ e) (v e) (w e)
    have hQm : MeasurableSet {x | Q e x} :=
      w1_near_treeQ_meas_generic A hA th pa h₁ h₂ (c e)
    have hshift : ∀ x (ξ : Pos),‖ξ‖≤3→Q e x→Q e (Function.update x 1 ((x 1).1+scRf N • ξ,(x 1).2)) := by
      intro x ξ _ hx
      obtain ⟨hspeed,htheta,hpast⟩ := hx
      refine ⟨?_,?_,?_⟩
      · intro k
        by_cases hk : k=1
        · subst k; simpa only [Function.update_self] using hspeed 1
        · rw [Function.update_of_ne hk]; exact hspeed k
      · simpa only [Function.update_of_ne (by decide : (0:Fin 4)≠1),Function.update_of_ne (by decide : (2:Fin 4)≠1)] using htheta
      · have hne : c e≠1 := by rcases hc e with h|h <;> rw [h] <;> decide
        simpa only [Function.update_of_ne hne,Function.update_of_ne (by decide : (3:Fin 4)≠1)] using hpast
    have hM : 0≤M e := by
      have hlen : 0≤t₂ e-t₁ e := sub_nonneg.mpr ht₁₂
      unfold M
      positivity
    refine ⟨hQm,hshift,hM,?_⟩
    have H := (hMass F N s (t₁ e) (t₂ e) (y e) (u e) (v e) (w e) (c e)
      (by omega) hF (hc e) ht₁ ht₁₂ ht₂ hy hu hyu hv hw hvw).2
    have hsub : {x | Q e x ∧ scBf N/4≤‖(F.E.φ F.α s (x 0)-F.E.φ F.α s (x 1)).2‖ ∧
          ∃ t∈Icc F.α F.θ,L.I.b-scRf N/scBf N≤t ∧ t≤L.T'+scRf N/scBf N ∧
            ‖(F.E.φ t s (x 0)-F.E.φ t s (x 1)).1‖≤20*scRf N}⊆
        {x : Fin 4→Phase | w1NearTree F N s (t₁ e) (t₂ e) (y e) (u e) (v e) (w e) (c e) x} := by
      rintro x ⟨⟨hspd,hθ,hp⟩,_,t,ht,_,_,hx⟩
      have ht' : t∈Icc F.α (F.α+scTau N) := ⟨ht.1,by linarith [ht.2,hF.ok.length]⟩
      have hs₁ := tasm_speed s P Bs T pad Cf cf hF (x 0) t ht' hτpad
      have hs₂ := tasm_speed s P Bs T pad Cf cf hF (x 1) t ht' hτpad
      have hs' : ‖(F.E.φ t s (x 0)).2-(F.E.φ t s (x 1)).2‖≤8*logScale N^2 := by
        nlinarith only [hs₁,hs₂,hspd 0,hspd 1,norm_sub_le (F.E.φ t s (x 0)).2 (F.E.φ t s (x 1)).2,hCτ,one_le_pow₀ hL (n:=2)]
      exact ⟨⟨t,ht',by simpa only [Prod.fst_sub] using hx,hs'⟩,hθ,hp⟩
    refine (mul_le_mul_of_nonneg_left ((measure_mono hsub).trans H) bot_le).trans_eq ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_pow (Nat.cast_nonneg N),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold M
    ring
  obtain ⟨G,hG,hgood⟩ := hclass F N L back (by omega) hF ha₁ hab hbl hT ι hι hιlog Q Q M hQ
  have hC' : Ct≤C := by unfold C; nlinarith
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hcnt⟩ := hgood Z hZ
  have hlog : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hlog' : Real.log N≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log (by exact_mod_cast (show 0<N by omega)) (by norm_num; nlinarith)
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hC' (pow_le_pow_left₀ hlog hlog' _) (pow_nonneg hlog _) (by unfold C; positivity)) (by unfold likelihoodScale; positivity)),?_⟩
  intro e z hz S hS hfine D hD
  have H := hcnt e z hz S hS hfine D hD
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  let V := (N:ℝ)^4*(scTau N*z^2)*
      (scTau N*(y e)^2*(u e*min 1 (u e^3)))*((t₂ e-t₁ e)*(v e)^2*(w e*min 1 (w e^3)))
  have hV : 0≤V := by
    obtain ⟨ha,hb,hc,hy,hu,_,hv,hw,_⟩ := hpar e
    have hlen : 0≤t₂ e-t₁ e := sub_nonneg.mpr hb
    unfold V
    positivity
  refine H.trans ?_
  calc
    _ = (Ct*Cm)*logScale N^2*V*(D:ℝ) := by
      unfold M V
      exact w1_near_tree_scale_eq _ _ _ _ _ _ _ _ _ _ hR.ne'
    _ ≤ C*logScale N^2*V*(D:ℝ) := by
      have h := show Ct*Cm≤C by unfold C; nlinarith
      gcongr
    _ = _ := rfl
end ChaosF.Proofs
