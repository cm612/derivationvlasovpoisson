module
public import ChaosF.Section7.Proofs.W1NearTripleMass
public import ChaosF.Section7.Proofs.TasmBase

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def w1NearTripleQ (F : Pred) (N : ℕ) (s a b v w : ℝ) (x : Fin 3→Phase) : Prop :=
  (∀ k,‖(x k).2‖≤logScale N^2) ∧ w1NearPast F s a b v w (x 0) (x 2)

set_option maxHeartbeats 750000 in
theorem w1_near_triple_class (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 0<κ) (ha : 0<a) (q₀ : ℕ) (C₀ : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.I.a∈Icc F.α F.θ→
      L.I.a≤L.I.b→L.I.b≤L.T'→L.T'≤F.θ→
      ∀ (ι : Type) [Fintype ι],(Fintype.card ι:ℝ)≤(N:ℝ)^q₀→
      (Fintype.card ι:ℝ)≤C₀*(Real.log N)^m₀→
      ∀ (t₁ t₂ v w : ι→ℝ),
      (∀ e,F.α≤t₁ e ∧ t₁ e≤t₂ e ∧ t₂ e≤F.α+scTau N ∧
        0<v e ∧ 0<w e ∧ v e≤(t₂ e-t₁ e)*w e)→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
      ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
        ∀ e,∀ z∈shells F.E N,∀ S : Finset (Fin 3→Fin N),
          (∀ x∈S,∀ i,x i∉O)→
          (∀ x∈S,Function.Injective x ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (x 0) (x 1) ∧
            w1NearTripleQ F N (L.I.from' back) (t₁ e) (t₂ e) (v e) (w e) (fun k=>Z (x k)))→
          ∀ D : ℕ,(∀ k,(S.filter fun x=>∃ i,x i=k).card≤D)→
          (S.card:ℝ)≤C*logScale N^2*((N:ℝ)^3*(scTau N*z^2)*
            ((t₂ e-t₁ e)*(v e)^2*(w e*min 1 (w e^3))))*D := by
  obtain ⟨Ct,hCt,m,N₁,hclass⟩ := tcl_class P hP Bs T pad Cf cf κ hκ 1 a ha q₀ C₀ m₀
  obtain ⟨Cm,hCm,N₂,hMass⟩ := w1_near_triple_mass P hP Bs T pad Cf cf
  obtain ⟨N₃,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄,hsmall⟩ := pth_work_scales Cf
  let C := Ct*(Cm+1)
  refine ⟨C,by unfold C; positivity,m,N₁+N₂+N₃+N₄+3,?_⟩
  intro F N L back hN hF ha₁ hab hbl hT ι _ hι hιlog t₁ t₂ v w hpar
  let s := L.I.from' back
  let Q := fun e=>w1NearTripleQ F N s (t₁ e) (t₂ e) (v e) (w e)
  let M := fun e=>Cm*logScale N^2*((N:ℝ)^3*(scTau N*scRf N^2)*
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
      (N:ℝ≥0∞)^3*(Measure.pi fun _ : Fin 3=>RepulsiveChaos.markLaw F.E.f s)
        {x | Q e x ∧ scBf N/4≤‖(F.E.φ F.α s (x 0)-F.E.φ F.α s (x 1)).2‖ ∧
          ∃ t∈Icc F.α F.θ,L.I.b-scRf N/scBf N≤t ∧ t≤L.T'+scRf N/scBf N ∧
            ‖(F.E.φ t s (x 0)-F.E.φ t s (x 1)).1‖≤20*scRf N}≤ENNReal.ofReal (M e) := by
    obtain ⟨ht₁,ht₁₂,ht₂,hv,hw,hvw⟩ := hpar e
    have hI : Icc (t₁ e) (t₂ e)⊆paddedWindow F.E.T pad := fun t ht=>hW t ⟨ht₁.trans ht.1,ht.2.trans ht₂⟩
    have h₂ : MeasurableSet {x : Phase×Phase | w1NearPast F s (t₁ e) (t₂ e) (v e) (w e) x.1 x.2} :=
      mkt_visit_meas hF.env.flow hs (t₁ e) (t₂ e) (v e) (w e) hI
    have hspd : MeasurableSet {x : Fin 3→Phase | ∀ k,‖(x k).2‖≤logScale N^2} := by
      have he : {x : Fin 3→Phase | ∀ k,‖(x k).2‖≤logScale N^2} =
          ⋂ k,{x : Fin 3→Phase | ‖(x k).2‖≤logScale N^2} := by ext x; simp
      rw [he]
      exact MeasurableSet.iInter fun k=>measurableSet_le (measurable_pi_apply k).snd.norm measurable_const
    have hm : Measurable (fun x : Fin 3→Phase=>(x 0,x 2)) := (measurable_pi_apply (0:Fin 3)).prodMk (measurable_pi_apply 2)
    have hQm : MeasurableSet {x | Q e x} := hspd.inter (h₂.preimage hm)
    have hshift : ∀ x (ξ : Pos),‖ξ‖≤3→Q e x→Q e (Function.update x 1 ((x 1).1+scRf N • ξ,(x 1).2)) := by
      intro x ξ _ hx
      obtain ⟨hspeed,hpast⟩ := hx
      refine ⟨?_,?_⟩
      · intro k
        by_cases hk : k=1
        · subst k; simpa only [Function.update_self] using hspeed 1
        · rw [Function.update_of_ne hk]; exact hspeed k
      · simpa only [Function.update_of_ne (by decide : (0:Fin 3)≠1),Function.update_of_ne (by decide : (2:Fin 3)≠1)] using hpast
    have hM : 0≤M e := by
      have hlen : 0≤t₂ e-t₁ e := sub_nonneg.mpr ht₁₂
      unfold M
      positivity
    refine ⟨hQm,hshift,hM,?_⟩
    have H := (hMass F N s (t₁ e) (t₂ e) (v e) (w e)
      (by omega) hF ht₁ ht₁₂ ht₂ hv hw hvw).2
    have hsub : {x | Q e x ∧ scBf N/4≤‖(F.E.φ F.α s (x 0)-F.E.φ F.α s (x 1)).2‖ ∧
          ∃ t∈Icc F.α F.θ,L.I.b-scRf N/scBf N≤t ∧ t≤L.T'+scRf N/scBf N ∧
            ‖(F.E.φ t s (x 0)-F.E.φ t s (x 1)).1‖≤20*scRf N}⊆
        {x : Fin 3→Phase | w1NearTriple F N s (t₁ e) (t₂ e) (v e) (w e) x} := by
      rintro x ⟨⟨hspd,hp⟩,_,t,ht,_,_,hx⟩
      have ht' : t∈Icc F.α (F.α+scTau N) := ⟨ht.1,by linarith [ht.2,hF.ok.length]⟩
      have hs₁ := tasm_speed s P Bs T pad Cf cf hF (x 0) t ht' hτpad
      have hs₂ := tasm_speed s P Bs T pad Cf cf hF (x 1) t ht' hτpad
      have hs' : ‖(F.E.φ t s (x 0)).2-(F.E.φ t s (x 1)).2‖≤8*logScale N^2 := by
        nlinarith only [hs₁,hs₂,hspd 0,hspd 1,norm_sub_le (F.E.φ t s (x 0)).2 (F.E.φ t s (x 1)).2,hCτ,one_le_pow₀ hL (n:=2)]
      exact ⟨⟨t,ht',by simpa only [Prod.fst_sub] using hx,hs'⟩,hp⟩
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
  let V := (N:ℝ)^3*(scTau N*z^2)*((t₂ e-t₁ e)*(v e)^2*(w e*min 1 (w e^3)))
  have hV : 0≤V := by
    obtain ⟨ha,hb,hc,hv,hw,_⟩ := hpar e
    have hlen : 0≤t₂ e-t₁ e := sub_nonneg.mpr hb
    unfold V
    positivity
  refine H.trans ?_
  calc
    _ = (Ct*Cm)*logScale N^2*V*(D:ℝ) := by unfold M V; field_simp [hR.ne'] <;> ring
    _ ≤ C*logScale N^2*V*(D:ℝ) := by
      have h := show Ct*Cm≤C by unfold C; nlinarith
      gcongr
    _ = _ := rfl
end ChaosF.Proofs
