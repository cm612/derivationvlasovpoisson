module

public import ChaosF.Section7.Proofs.HatPropPartnerFarSum

/-! # Far direct partner weighted sum on the translated law -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical MeasureTheory

/-- The far part of the partner tuple bound, simultaneously for all
retained sets avoiding one deletion set. The only extra factor incurred
by using the descending shell catalogue is a universal constant. -/
theorem w2_hat_partner_far (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f L.I.a) X M →
      F.OffGood N L.I.a a fun Zh ξ =>
        let Z := shift Zh ξ
        let Y := arr_hat_y F L χ Zh Z
        ∃ O : Finset (Fin N), (O.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
          ∀ S : Finset (Fin N), (∀ i ∈ S, i ∉ O) → (∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N^2) →
          ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ U : Finset (Fin (n+2) → Fin N),
          (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧
            Fine F L false Z Y κ z (Icc L.I.b L.T') (e 0) (e 1) ∧
            L.I.pr F.E false (Z (e 0)) (Z (e 1)) ∈ Icc (scRdir N) (dPlus L.I.h N) ∧
            scRf N ≤ L.I.pr F.E false (Z (e 0)) (Z (e 1)) ∧
            X (fun i => Z (e i)) ∈ Icc (scTau N^2) 1) →
          ∀ D : ℕ, (∀ v, (U.filter fun e => ∃ i, e i=v).card ≤ D) →
          charge N/z^2 * ∑ e ∈ U, L.I.pb F.E false (Z (e 0)) (Z (e 1)) * X (fun i => Z (e i)) ≤
            (C*logScale N^m)*M*D := by
  obtain ⟨Ac,hAc,Nc,Hc⟩ := arr_direct_grid
  obtain ⟨A,hA,m,Nf,Hf⟩ := w2_hat_part_far_class P hP Bs T pad Cf cf (2*κ) (by linarith) a ha
    n 22 Ac 4 χ hχ
  obtain ⟨Ns,Hs⟩ := arr_direct_speeds P Bs T pad Cf cf κ
  obtain ⟨Nt,Ht⟩ := stg_pair_scales P Bs T pad Cf cf κ
  let C := A+512*(4*A)*(16*Ac)
  refine ⟨C,by dsimp [C]; positivity,m+8,Nc+Nf+Ns+Nt+3,?_⟩
  intro F N L hN hF hOut X M hX
  obtain ⟨K,hK,hKlog,hKpol⟩ := Hc N (by omega) F.E hF.env.beta
  obtain ⟨Λl,hOut'⟩ := hOut
  have hOk : ∃ R, L.Ok F R := ⟨Λl,hOut'.1⟩
  obtain ⟨hd,_⟩ := Hs F N L false (by omega) hF hOk
  obtain ⟨hτpad,hsm,hlog,hκρ⟩ := Ht F N L.I.a (by omega) hF
  let u (p : ↥K) := p.1.1.2
  let y (p : ↥K) := p.1.2.1
  let v (p : ↥K) := p.1.2.2
  have hH := Hf F N L (by omega) hF ⟨Λl,hOut'⟩ (↥K) (by simpa using hKpol)
    (by simpa using hKlog) X M hX u y v (fun p => (hK.valid _ p.2).2.1.1)
    (fun p => (hK.valid _ p.2).2.2.2)
  refine arr_hat_mono hH ?_
  intro Zh ξ
  dsimp only
  let Z := shift Zh ξ
  let Y := arr_hat_y F L χ Zh Z
  rintro ⟨O,hO,hcount⟩
  have hlog₁ := st_logScale_one hF.two
  have hpr : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨O,hO.trans ?_,?_⟩
  · have hA' : A ≤ C := by dsimp [C]; linarith [show 0 ≤ 512*(4*A)*(16*Ac) by positivity]
    gcongr
    omega
  intro S havoid hspeed z hz U hU D hD
  have hKlog' : (K.card:ℝ) ≤ (16*Ac)*logScale N^4 := by
    have hlog₀ : 0 ≤ Real.log N := by linarith
    have hle := (tasm_logScale N (by omega)).2.1
    exact hKlog.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog₀ hle 4) hAc.le).trans
      (by have h₁ := pow_nonneg (zero_le_one.trans hlog₁) 4; nlinarith))
  refine (w2_hat_part_far_sum Y hF.two (by linarith) (show 0 ≤ 4*A by positivity) (show 0 ≤ 16*Ac by positivity)
    hX.1 hK hKlog' hd ?_ ?_ z hz U hU D hD).trans ?_
  · intro i hi j hj r hr
    obtain ⟨hlo,hhi,hvel⟩ := stg_pair_speed F L false Z P Bs T pad Cf cf κ r hF hτpad hsm hlog
      Y (Icc L.I.b L.T') i j (hspeed i hi) (hspeed j hj) hr (by omega)
    have hbf : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h₁ : scBf N/4 ≤ spd F L false Z i j := by linarith
    have hh := (hvel _ h₁ le_rfl (by linarith)).1
    have hvel' : ‖(Z i).2-(Z j).2‖ ≤ L.I.pu F.E false (Z i) (Z j) := le_max_left _ _
    refine ⟨⟨hlo,hhi.trans ?_⟩,by linarith⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (tasm_logScale N (by omega)).2.1 2) (by norm_num)
  · intro p hp R hR D' hD'
    by_cases hpr : scRf N ≤ p.2.1
    swap
    · have he : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
        hpr ((hR e he).2.2.2.2.1.1.trans (hR e he).2.2.2.2.1.2)
      rw [he,Finset.card_empty,Nat.cast_zero]
      have ⟨_,hu,hr,hv⟩ := hK.valid p hp
      have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
      have hu' : 0 ≤ p.1.2 := (div_nonneg (Real.rpow_nonneg hN'.le _) (by norm_num)).trans hu.1
      have hr' : 0 ≤ p.2.1 := (show 0 ≤ scRdir N by unfold scRdir scRf powScale; positivity).trans hr
      have := hX.1
      unfold arr_DMass
      positivity
    have hpz := (hK.valid _ hp).1
    have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
    have hzp : 0 < p.1.1 := (Real.rpow_pos_of_pos hN' _).trans_le hpz.1
    have hρ : 0 ≤ scRho N := Real.rpow_nonneg hN'.le _
    obtain ⟨r,hr,h₁,h₂⟩ := pth_work_shell F hF.two hF.env.beta _ hzp.le (by linarith [hpz.2])
    have hrρ := (pth_work_shell_range F hF.two hF.env.beta r hr).2
    rw [max_eq_right hpz.1] at h₂
    let pc : ↥K := ⟨p,hp⟩
    have hav (e) (he : e ∈ R) (i : Fin (n+2)) : e i ∉ O :=
      havoid (e i) ((hR e he).2.1 i)
    have hex (e) (he : e ∈ R) : Function.Injective e ∧
        Fine F L false Z Y (2*κ) r (Icc L.I.b L.T') (e 0) (e 1) ∧
        u pc/2 ≤ ‖(Z (e 0)).2-(Z (e 1)).2‖ ∧ ‖(Z (e 0)).2-(Z (e 1)).2‖ ≤ 4*u pc ∧
        scRf N ≤ L.I.pr F.E false (Z (e 0)) (Z (e 1)) ∧
        L.I.pr F.E false (Z (e 0)) (Z (e 1)) ≤ y pc ∧ v pc ≤ X (fun i => Z (e i)) := by
      obtain ⟨hi,hmem,hf,hs,hq,hx⟩ := hR e he
      have hv₀ := (hK.valid _ hp).2.1.1
      have hf' : Fine F L false Z Y (2*κ) r (Icc L.I.b L.T') (e 0) (e 1) := by
        obtain ⟨hne,hsp,t,ht,hv'⟩ := hf
        exact ⟨hne,hsp,t,ht,hv'.trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hκ)])⟩
      obtain ⟨_,_,hspeed'⟩ := stg_pair_speed F L false Z P Bs T pad Cf cf κ p.1.1 hF hτpad hsm hlog
        Y (Icc L.I.b L.T') (e 0) (e 1) (hspeed _ (hmem 0)) (hspeed _ (hmem 1)) hf (by omega)
      obtain ⟨hlo,hhi⟩ := hspeed' _ hv₀ hs.1 hs.2
      exact ⟨hi,hf',hlo,hhi,hq.1,hq.2,hx⟩
    have hC := hcount pc r hr hrρ R hav hex D' hD'
    rw [show y pc = p.2.1 from rfl,max_eq_left hpr] at hC
    have hr0 := (Real.rpow_nonneg hN'.le _).trans (pth_work_shell_range F hF.two hF.env.beta r hr).1
    have hR : r^2 ≤ (2*p.1.1)^2 := pow_le_pow_left₀ hr0 h₂ 2
    have hv : 0 < v pc := (hK.valid _ hp).2.2.2
    have hcoef : 0 ≤ A*(N:ℝ)^2*p.2.1*(u pc)^3*(M/(v pc))*D' := by
      have hy : 0 ≤ p.2.1 := (Real.rpow_nonneg hN'.le _).trans hpr
      have hu : 0 ≤ u pc := (div_nonneg (Real.rpow_nonneg hN'.le _) (by norm_num)).trans (hK.valid _ hp).2.1.1
      have := hX.1
      positivity
    refine hC.trans ?_
    unfold arr_DMass
    change A*(N:ℝ)^2*p.2.1*r^2*(u pc)^3*(M/(v pc))*D' ≤ _
    convert mul_le_mul_of_nonneg_left hR hcoef using 1 <;> dsimp [u,v,pc] <;> ring
  · have hmul : 512*(4*A)*(16*Ac) ≤ C := by dsimp [C]; linarith
    have hm : logScale N^8 ≤ logScale N^(m+8) := pow_le_pow_right₀ hlog₁ (by omega)
    gcongr
    exact hX.1

end ChaosF.Proofs
