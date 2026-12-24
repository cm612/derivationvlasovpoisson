module
public import ChaosF.Section5.Proofs.FutureBinActual

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S3

set_option maxHeartbeats 650000 in
/-- Package the true-hit and both valid past-bin incidences into the
exact first-price and wedge product kernels. -/
theorem future_bin_inclusion {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N K : ℕ} (hN : 2≤N) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (back : Bool) (Z : Config N) (p : FutureBinIdx K) (q : FutureQuad N) (r : ℝ)
    (hValid : FutureBinValid N K p) (hr : 0<r) (hrh : r≤scH N)
    (hτ1 : scTau N≤1/4) (hsmall₁ : Cf*scH N≤1/16) (hsmall₂ : Cf*scH N^2≤1/16)
    (hsm : max 1 Cf*(2*scH N+2*scTau N)≤1/21)
    (hW : ∀ t∈Icc (-(2*scTau N)) (2*scTau N),I.b+t∈paddedWindow E.T pad)
    (hij : q.1≠q.2.1) (hik : q.1≠q.2.2.1)
    (hY : I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinY N p.1)
    (hU : 2*I.pu E back (Z q.1) (Z q.2.2.1)≤futureBinU N p.2.1)
    (hcap : max (scd N/scH N) ‖(I.path E back I.b (Z q.1)).2-(I.path E back I.b (Z q.2.1)).2‖≤20*logScale N^2)
    (hvel : ∀ t∈Icc 0 (scTau N),‖(ref E.φ I.b t (I.path E back I.b (Z q.1))).2-
      (ref E.φ I.b t (I.path E back I.b (Z q.2.1))).2‖≤20*logScale N^2)
    (hHit : FutureActualHit E I.b (scTau N) r (I.path E back I.b (Z q.1)) (I.path E back I.b (Z q.2.1))) :
    let w := fun i=>I.path E back I.b (Z i)
    let V := 20*logScale N^2
    let J := futureVisitMask E I.b (2*scTau N) r V (scd N/scH N) V
    let P := futureOneKernel E I.b (2*scH N) (futureBinY N p.1) (futureBinU N p.2.1) true true
    let D := futureJointSameKernel E I.b (scH N) (scTau N) (futureBinY N p.1) r (futureBinU N p.2.1)
    let a := if p.2.2.2.2 then q.2.2.1 else q.1
    (q.2.2.1=q.2.2.2 → futureInternalFirst J P D q w=1) ∧
    (q.1≠q.2.2.2 → q.2.2.1≠q.2.2.2 →
      I.pr E back (Z a) (Z q.2.2.2)≤futureBinY N p.2.2.1 →
      2*I.pu E back (Z a) (Z q.2.2.2)≤futureBinU N p.2.2.2.1 →
      futureInternalWedge J P
        (futureOneKernel E I.b (2*scH N) (futureBinY N p.2.2.1) (futureBinU N p.2.2.2.1) true true)
        D (futureJointKernel E I.b (2*scH N) (2*scTau N) (futureBinY N p.2.2.1) r (futureBinU N p.2.2.2.1) V)
        p.2.2.2.2 q w=1) := by
  intro w V J P D a
  obtain ⟨hh,hτ,hd,_,_,hhτ,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  obtain ⟨huV,hvV,hyu,hzv⟩ := hValid
  let y := futureBinY N p.1
  let u := futureBinU N p.2.1
  let z := futureBinY N p.2.2.1
  let v := futureBinU N p.2.2.2.1
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hy : 0<y := by unfold y futureBinY; positivity
  have hu : 0<u := by unfold u futureBinU futureBinY; positivity
  have hz : 0<z := by unfold z futureBinY; positivity
  have hv : 0<v := by unfold v futureBinU futureBinY; positivity
  have hl := mid_logScale_one_le N hN
  have hV : 0<V := by unfold V; positivity
  have hrV : r≤V := hrh.trans (hh1.trans (by unfold V; nlinarith))
  have hroom : r/(4*V)≤scTau N := by
    have hV1 : 1≤V := by unfold V; nlinarith
    apply (div_le_iff₀ (by positivity : 0<4*V)).2
    have h := mul_le_mul_of_nonneg_left hV1 hτ.le
    nlinarith only [hrh,hhτ,h,hτ]
  have ht₀ : I.b∈paddedWindow E.T pad := by simpa using hW 0 ⟨by linarith,by linarith⟩
  have hsmτ : max 1 Cf*(2*scTau N)≤1/21 := (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _))).trans hsm
  have hsmh : max 1 Cf*(2*scH N)≤1/21 := (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _))).trans hsm
  have hWp (t : ℝ) (ht' : t∈Icc (-(2*I.h)) (2*I.h)) : I.b+t∈paddedWindow E.T pad := by
    rw [hI.1] at ht'; exact hW t ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
  have hWj (t : ℝ) (ht' : t∈Icc (-(2*I.h)) (2*scTau N)) : I.b+t∈paddedWindow E.T pad := by
    rw [hI.1] at ht'; exact hW t ⟨by linarith [ht'.1],ht'.2⟩
  have hJ : J (w q.1) (w q.2.1)=1 :=
    future_actual_hit_mask hE ht₀ hτ hW hsmτ hr hV hrV hroom _ _ hcap hvel hHit
  have hP : P (w q.1) (w q.2.2.1)=1 := by
    have hs : I.pr E back (Z q.1) (Z q.2.2.1)≤y := hY
    have hv' : I.pu E back (Z q.1) (Z q.2.2.1)≤u/2 := by linarith only [hU]
    have hpos : 0<u/2 := by positivity
    have hRU : y≤2*I.h*(u/2) := by rw [hI.1]; linarith only [hyu]
    have he := future_price_bin_test hE (by omega) I ht (hI.1 ▸ hh) (hI.1 ▸ hh1) (hI.1 ▸ hsmall₁)
      (hI.1 ▸ hsmall₂) (hI.1 ▸ hsmh) hWp back (Z q.1) (Z q.2.2.1) y (u/2) hy hpos hRU hs hv'
    change futureOneKernel E I.b (2*scH N) y u true true (w q.1) (w q.2.2.1)=1
    simpa only [hI.1,show 2*(u/2)=u by ring] using he
  have hDsame (he : q.2.1=q.2.2.1) : D (w q.1) (w q.2.1)=1 := by
    have hY' : I.pr E back (Z q.2.1) (Z q.1)≤y := by rw [(future_price_sym I back (Z q.2.1) (Z q.1)).1,he]; exact hY
    have hU' : 2*I.pu E back (Z q.2.1) (Z q.1)≤u := by rw [(future_price_sym I back (Z q.2.1) (Z q.1)).2,he]; exact hU
    have hHit' : FutureActualHit E I.b (scTau N) r (w q.2.1) (w q.1) := by
      obtain ⟨t,ht,hx⟩ := hHit
      exact ⟨t,ht,by rw [norm_sub_rev]; exact hx⟩
    have hd := future_actual_price_same hE (by omega) I ht (hI.1 ▸ hh) (hI.1 ▸ hh1) (hI.1 ▸ hsmall₁) (hI.1 ▸ hsmall₂)
      (scTau N) r y u (hI.1 ▸ hhτ) hτ1 hr hy hu (hI.1 ▸ hyu) hWj (hI.1 ▸ hsm) back (Z q.2.1) (Z q.1) hY' hU' hHit'
    simpa only [D,w,hI.1] using hd
  constructor
  · intro he
    unfold futureInternalFirst
    rw [if_pos ⟨hij,hik,he⟩]
    by_cases hjk : q.2.1=q.2.2.1
    · rw [if_pos hjk,hDsame hjk]
    · rw [if_neg hjk,hJ,hP,mul_one]
  · intro hil hkl hZ hV'
    let Q := futureOneKernel E I.b (2*scH N) z v true true
    have hQ : Q (w a) (w q.2.2.2)=1 := by
      have hv' : I.pu E back (Z a) (Z q.2.2.2)≤v/2 := by linarith only [hV']
      have hRU : z≤2*I.h*(v/2) := by rw [hI.1]; linarith only [hzv]
      have he := future_price_bin_test hE (by omega) I ht (hI.1 ▸ hh) (hI.1 ▸ hh1) (hI.1 ▸ hsmall₁)
        (hI.1 ▸ hsmall₂) (hI.1 ▸ hsmh) hWp back (Z a) (Z q.2.2.2) z (v/2) hz (by positivity) hRU hZ hv'
      change futureOneKernel E I.b (2*scH N) z v true true (w a) (w q.2.2.2)=1
      simpa only [hI.1,show 2*(v/2)=v by ring] using he
    have hDjoint (he : q.2.1=q.2.2.2) :
      futureJointKernel E I.b (2*scH N) (2*scTau N) z r v V (w a) (w q.1) (w q.2.1)=1 := by
      have hY' : I.pr E back (Z q.2.1) (Z a)≤z := by rw [(future_price_sym I back (Z q.2.1) (Z a)).1,he]; exact hZ
      have hU' : 2*I.pu E back (Z q.2.1) (Z a)≤v := by rw [(future_price_sym I back (Z q.2.1) (Z a)).2,he]; exact hV'
      have hHit' : FutureActualHit E I.b (scTau N) r (w q.2.1) (w q.1) := by
        obtain ⟨t,ht,hx⟩ := hHit
        exact ⟨t,ht,by rw [norm_sub_rev]; exact hx⟩
      have hvel' (t : ℝ) (ht' : t∈Icc 0 (scTau N)) :
          ‖(ref E.φ I.b t (w q.2.1)).2-(ref E.φ I.b t (w q.1)).2‖≤V := by rw [norm_sub_rev]; exact hvel t ht'
      have hd' := future_actual_price_joint hE (by omega) I ht (hI.1 ▸ hh) (hI.1 ▸ hh1)
        (hI.1 ▸ hsmall₁) (hI.1 ▸ hsmall₂) (scTau N) r z v V (hI.1 ▸ hhτ) hr hz hv hV (hI.1 ▸ hzv)
        hrV hroom hWj (hI.1 ▸ hsm) back (Z q.2.1) (Z a) (Z q.1) hY' hU' hHit' hvel'
      simpa only [hI.1,w] using hd'
    have hQe : futureOneKernel E I.b (2*scH N) (futureBinY N p.2.2.1) (futureBinU N p.2.2.2.1) true true
        (w (if p.2.2.2.2 then q.2.2.1 else q.1)) (w q.2.2.2)=1 := hQ
    unfold futureInternalWedge
    dsimp only
    rw [if_pos ⟨hij,hik,hil,hkl⟩]
    by_cases hjk : q.2.1=q.2.2.1
    · rw [if_pos hjk,hDsame hjk,hQe,mul_one]
    · rw [if_neg hjk]
      by_cases hjl : q.2.1=q.2.2.2
      · rw [if_pos hjl,hDjoint hjl,hP,mul_one]
      · rw [if_neg hjl,hJ,hP,hQe]; norm_num
end ChaosF.Proofs
