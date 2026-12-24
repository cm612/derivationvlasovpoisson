module
public import ChaosF.Section5.Proofs.FutureActualTuples

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

/-- Deterministic inputs to the internal tuple calculation; the
velocity and time-room fields are proved by FutureActualGeometry,
and prices are the frozen source-list data. -/
structure FutureActualData (E : Env) {N : ℕ} (I : Step N) (back : Bool) (Z : Config N)
    (pad Cf cf r Λ : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  env : E.Good pad Cf cf
  Nlarge : 2≤N
  inner : I.Inner
  time : I.InTime E.T
  hr : 0<r
  hrh : r≤scH N
  tau : scTau N≤1/4
  small₁ : Cf*scH N≤1/16
  small₂ : Cf*scH N^2≤1/16
  sm : max 1 Cf*(2*scH N+2*scTau N)≤1/21
  window : ∀ t∈Icc (-(2*scTau N)) (2*scTau N),I.b+t∈paddedWindow E.T pad
  sub : S⊆S₀
  prices : I.Prices E back Λ S₀ Z
  cap : ∀ i∈S,∀ j∈S,max (scd N/scH N) ‖(I.path E back I.b (Z i)).2-(I.path E back I.b (Z j)).2‖≤20*logScale N^2
  vel : ∀ i∈S,∀ j∈S,∀ t∈Icc 0 (scTau N),‖(ChaosF.S3.ref E.φ I.b t (I.path E back I.b (Z i))).2-
      (ChaosF.S3.ref E.φ I.b t (I.path E back I.b (Z j))).2‖≤20*logScale N^2

namespace FutureActualData
variable {E : Env} {N : ℕ} {I : Step N} {back : Bool} {Z : Config N}
variable {pad Cf cf r Λ : ℝ} {S₀ S : Finset (Fin N)}

def near (E : Env) (I : Step N) (back : Bool) (Z : Config N) (i j : Fin N) : Prop := I.near E back (Z i) (Z j)
def close (E : Env) (I : Step N) (back : Bool) (Z : Config N) (i j : Fin N) : Prop := I.pr E back (Z i) (Z j)≤I.d
def hit (E : Env) (I : Step N) (back : Bool) (Z : Config N) (r : ℝ) (i j : Fin N) : Prop :=
  FutureActualHit E I.b (scTau N) r (I.path E back I.b (Z i)) (I.path E back I.b (Z j))

theorem close_near (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) (i j : Fin N) :
    close E I back Z i j → near E I back Z i j := by
  intro hj
  unfold near Step.near
  exact hj.trans (by rw [h.inner.1,h.inner.2]; exact (future_price_scales N h.Nlarge).1)

theorem price_bounds (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S)
    (i j : Fin N) (hi : i∈S₀) (hj : j∈S₀) (hn : near E I back Z i j) :
    (N:ℝ)⁻¹≤I.pr E back (Z i) (Z j) ∧ I.pr E back (Z i) (Z j)≤scH N ∧
    (N:ℝ)⁻¹≤I.pu E back (Z i) (Z j) ∧ I.pu E back (Z i) (Z j)≤4*logScale N^2 ∧
      I.pr E back (Z i) (Z j)≤scH N*I.pu E back (Z i) (Z j) := by
  simpa only [h.inner.1] using future_price_range h.env h.Nlarge I h.inner h.time back Z S₀ Λ h.prices i j hi hj hn

/-- All the geometrical tests hold for every actual first-price
tuple with its selected bin. -/
theorem first_dom (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K : ℕ}
    (p : FutureBinIdx K) (hValid : FutureBinValid N K p) (q : FutureQuad N)
    (hq : q∈futureFirstSet S₀ S (near E I back Z) (hit E I back Z r))
    (hY : I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinY N p.1 ∧
      futureBinY N p.1≤2*I.pr E back (Z q.1) (Z q.2.2.1))
    (hU : 2*I.pu E back (Z q.1) (Z q.2.2.1)≤futureBinU N p.2.1 ∧
      futureBinU N p.2.1≤4*I.pu E back (Z q.1) (Z q.2.2.1)) :
    S4.aStep N*I.pb E back (Z q.1) (Z q.2.2.1)^2/I.pu E back (Z q.1) (Z q.2.2.1)≤
      futureBinFirst E N K I.b r p q (fun i=>I.path E back I.b (Z i)) := by
  obtain ⟨hi,hj,hij,hk,hik,hkl,hn,hhit⟩ := (future_first_set_mem _ _ _ _ _).mp hq
  obtain ⟨hy,_,hu,_,_⟩ := h.price_bounds q.1 q.2.2.1 (h.sub hi) hk hn
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hy0 : 0<I.pr E back (Z q.1) (Z q.2.2.1) := (inv_pos.mpr hNpos).trans_le hy
  have hu0 : 0<I.pu E back (Z q.1) (Z q.2.2.1) := (inv_pos.mpr hNpos).trans_le hu
  have hInc := future_bin_inclusion h.env h.Nlarge I h.inner h.time back Z p q r hValid h.hr h.hrh h.tau
    h.small₁ h.small₂ h.sm h.window hij hik hY.1 hU.1 (h.cap q.1 hi q.2.1 hj) (h.vel q.1 hi q.2.1 hj) hhit
  refine future_actual_first_weight I back Z p q _ r h.Nlarge hy0 hu0 hY ⟨?_,hU.2⟩ (hInc.1 hkl)
  linarith [hU.1]

theorem wedge_dom (h : FutureActualData E I back Z pad Cf cf r Λ S₀ S) {K : ℕ}
    (p : FutureBinIdx K) (hValid : FutureBinValid N K p) (q : FutureQuad N)
    (hq : q∈futureWedgeSet S₀ S (near E I back Z) (close E I back Z) (hit E I back Z r) p.2.2.2.2)
    (hY : I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinY N p.1 ∧
      futureBinY N p.1≤2*I.pr E back (Z q.1) (Z q.2.2.1))
    (hU : 2*I.pu E back (Z q.1) (Z q.2.2.1)≤futureBinU N p.2.1 ∧
      futureBinU N p.2.1≤4*I.pu E back (Z q.1) (Z q.2.2.1)) :
    let a := if p.2.2.2.2 then q.2.2.1 else q.1
    (I.pr E back (Z a) (Z q.2.2.2)≤futureBinY N p.2.2.1 ∧
      futureBinY N p.2.2.1≤2*I.pr E back (Z a) (Z q.2.2.2)) →
    (2*I.pu E back (Z a) (Z q.2.2.2)≤futureBinU N p.2.2.2.1 ∧
      futureBinU N p.2.2.2.1≤4*I.pu E back (Z a) (Z q.2.2.2)) →
    I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z a) (Z q.2.2.2)/
      I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinWedge E N K I.b r p q (fun i=>I.path E back I.b (Z i)) := by
  intro a hZ hV
  obtain ⟨hi,hj,hij,hk,hik,hl,hil,hkl,hn,hc,hhit⟩ := (future_wedge_set_mem _ _ _ _ _ _ _).mp hq
  have ha : a∈S₀ := by
    unfold a
    split
    · exact hk
    · exact h.sub hi
  obtain ⟨hy,_,hu,_,_⟩ := h.price_bounds q.1 q.2.2.1 (h.sub hi) hk hn
  obtain ⟨hz,_,hv,_,_⟩ := h.price_bounds a q.2.2.2 ha hl (h.close_near _ _ hc)
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hy0 : 0<I.pr E back (Z q.1) (Z q.2.2.1) := (inv_pos.mpr hNpos).trans_le hy
  have hu0 : 0<I.pu E back (Z q.1) (Z q.2.2.1) := (inv_pos.mpr hNpos).trans_le hu
  have hz0 : 0<I.pr E back (Z a) (Z q.2.2.2) := (inv_pos.mpr hNpos).trans_le hz
  have hv0 : 0<I.pu E back (Z a) (Z q.2.2.2) := (inv_pos.mpr hNpos).trans_le hv
  have hInc := future_bin_inclusion h.env h.Nlarge I h.inner h.time back Z p q r hValid h.hr h.hrh h.tau
    h.small₁ h.small₂ h.sm h.window hij hik hY.1 hU.1 (h.cap q.1 hi q.2.1 hj) (h.vel q.1 hi q.2.1 hj) hhit
  refine future_actual_wedge_weight I h.inner back Z p q _ r h.Nlarge hy0 hu0 hz0 hv0 hY ⟨?_,hU.2⟩ hZ ⟨?_,hV.2⟩ (hInc.2 hil hkl hZ.1 hV.1)
  · linarith [hU.1]
  · linarith [hV.1]
end FutureActualData
end ChaosF.Proofs
