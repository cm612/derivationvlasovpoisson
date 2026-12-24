module
public import ChaosF.Section5.Proofs.FutureInternalBinTest

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S3

/-- True future hit before τ, no measurability is needed for the
adaptive mask. The product-test kernel uses the longer horizon. -/
def FutureActualHit (E : Env) (t₀ τ r : ℝ) (x y : Phase) : Prop :=
  ∃ t∈Icc 0 τ,‖(ref E.φ t₀ t x).1-(ref E.φ t₀ t y).1‖≤r

/-- A true future hit on a retained pair is covered by the same
future visit mask as in the exterior estimate. -/
theorem future_actual_hit_mask {E : Env} {pad Cf cf t₀ τ r V b : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hτ : 0<τ)
    (hW : ∀ t∈Icc (-(2*τ)) (2*τ),t₀+t∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*τ)≤1/21) (hr : 0<r) (hV : 0<V) (hrV : r≤V)
    (hroom : r/(4*V)≤τ) (x y : Phase) (hcap : max b ‖x.2-y.2‖≤V)
    (hvel : ∀ t∈Icc 0 τ,‖(ref E.φ t₀ t x).2-(ref E.φ t₀ t y).2‖≤V)
    (hHit : FutureActualHit E t₀ τ r x y) :
    futureVisitMask E t₀ (2*τ) r V b V x y=1 := by
  obtain ⟨t,ht,hx⟩ := hHit
  unfold futureVisitMask
  rw [if_pos hcap]
  exact future_one_hit hE ht₀ (by positivity) hW hsm hr hV hrV ht.1
    (by linarith [ht.2]) false false x y (by simpa using hx) (by simpa using hvel t ht)

/-- A repeated future/internal label with a valid bin is covered by
the checked wide same-label joint kernel. -/
theorem future_actual_price_same {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 1≤N) (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h) (hh1 : I.h≤1)
    (hsmall₁ : Cf*I.h≤1/16) (hsmall₂ : Cf*I.h^2≤1/16)
    (τ r y u : ℝ) (hτ : I.h≤τ) (hτ1 : τ≤1/4)
    (hr : 0<r) (hy : 0<y) (hu : 0<u) (hyu : y≤I.h*u)
    (hW : ∀ w∈Icc (-(2*I.h)) (2*τ),I.b+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*I.h+2*τ)≤1/21)
    (back : Bool) (x k : Phase) (hpr : I.pr E back x k≤y) (hpu : 2*I.pu E back x k≤u)
    (hHit : FutureActualHit E I.b τ r (I.path E back I.b x) (I.path E back I.b k)) :
    futureJointSameKernel E I.b I.h τ y r u (I.path E back I.b k) (I.path E back I.b x)=1 := by
  obtain ⟨_,_,_,a,ha,hx,hv⟩ := future_price_hit hE hN I hI hh hh1 hsmall₁ hsmall₂ back x k
  obtain ⟨b,hb,hX⟩ := hHit
  have ht₀ : I.b∈paddedWindow E.T pad := by simpa using hW 0 ⟨by linarith,by linarith⟩
  exact future_joint_same_hit_wide hE ht₀ hh hh1 hτ hτ1 hW hsm hy hr hu hyu ha hb
    (I.path E back I.b k) (I.path E back I.b x) (hx.trans hpr) (hv.trans hpu) hX

/-- A future mark lying on a different internal edge is covered by
the three-mark kernel with its two genuinely different centres. -/
theorem future_actual_price_joint {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 1≤N) (I : Step N) (hI : I.InTime E.T) (hh : 0<I.h) (hh1 : I.h≤1)
    (hsmall₁ : Cf*I.h≤1/16) (hsmall₂ : Cf*I.h^2≤1/16)
    (τ r y u V : ℝ) (hτ : I.h≤τ)
    (hr : 0<r) (hy : 0<y) (hu : 0<u) (hV : 0<V) (hyu : y≤I.h*u)
    (hrV : r≤V) (hroom : r/(4*V)≤τ)
    (hW : ∀ w∈Icc (-(2*I.h)) (2*τ),I.b+w∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*I.h+2*τ)≤1/21)
    (back : Bool) (x k i : Phase) (hpr : I.pr E back x k≤y) (hpu : 2*I.pu E back x k≤u)
    (hHit : FutureActualHit E I.b τ r (I.path E back I.b x) (I.path E back I.b i))
    (hvel : ∀ t∈Icc 0 τ,‖(ref E.φ I.b t (I.path E back I.b x)).2-
      (ref E.φ I.b t (I.path E back I.b i)).2‖≤V) :
    futureJointKernel E I.b (2*I.h) (2*τ) y r u V (I.path E back I.b k) (I.path E back I.b i) (I.path E back I.b x)=1 := by
  obtain ⟨_,_,_,a,ha,hx,hv⟩ := future_price_hit hE hN I hI hh hh1 hsmall₁ hsmall₂ back x k
  obtain ⟨b,hb,hX⟩ := hHit
  have ht₀ : I.b∈paddedWindow E.T pad := by simpa using hW 0 ⟨by linarith,by linarith⟩
  have hroomA : a+y/(4*u)≤2*I.h := by
    have he : y/(4*u)≤I.h := (div_le_iff₀ (by positivity : 0<4*u)).mpr (by nlinarith [hyu,mul_nonneg hh.le hu.le])
    linarith [ha.2]
  have hY : y≤u := hyu.trans (mul_le_of_le_one_left hu.le hh1)
  unfold futureJointKernel
  exact if_pos (future_joint_hit hE ht₀ (by positivity) (by linarith : 0≤2*τ) hW hsm
    (I.path E back I.b k) (I.path E back I.b i) (I.path E back I.b x) y r u V a b
    hy hr hu hV hY hrV ha.1 hb.1 hroomA (by linarith [hb.2]) (hx.trans hpr) (hv.trans hpu) hX (hvel b hb))
end ChaosF.Proofs
