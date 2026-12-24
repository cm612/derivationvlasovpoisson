module
public import ChaosF.Section5.Proofs.FutureActualGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set ChaosF.S3

/-- Full first- and second-price testing terms dominate the actual
weights once the true encounters have been included. -/
theorem future_actual_first_weight {E : Env} {N K : ℕ} (I : Step N) (back : Bool)
    (Z : Config N) (p : FutureBinIdx K) (q : FutureQuad N) (w : Config N) (r : ℝ)
    (hN : 2≤N) (hy : 0<I.pr E back (Z q.1) (Z q.2.2.1))
    (hu : 0<I.pu E back (Z q.1) (Z q.2.2.1))
    (hY : I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinY N p.1 ∧
      futureBinY N p.1≤2*I.pr E back (Z q.1) (Z q.2.2.1))
    (hU : I.pu E back (Z q.1) (Z q.2.2.1)≤futureBinU N p.2.1 ∧
      futureBinU N p.2.1≤4*I.pu E back (Z q.1) (Z q.2.2.1))
    (hHit : futureInternalFirst
      (futureVisitMask E I.b (2*scTau N) r (20*logScale N^2) (scd N/scH N) (20*logScale N^2))
      (futureOneKernel E I.b (2*scH N) (futureBinY N p.1) (futureBinU N p.2.1) true true)
      (futureJointSameKernel E I.b (scH N) (scTau N) (futureBinY N p.1) r (futureBinU N p.2.1)) q w=1) :
    S4.aStep N*I.pb E back (Z q.1) (Z q.2.2.1)^2/I.pu E back (Z q.1) (Z q.2.2.1)≤
      futureBinFirst E N K I.b r p q w := by
  have hA := zero_le_one.trans (future_aStep_lower N hN).1
  have hq : 0≤charge N := by unfold charge; positivity
  have h := (future_price_weight_bin_wide (charge N) (S4.aStep N) 0
    (I.pr E back (Z q.1) (Z q.2.2.1)) (I.pu E back (Z q.1) (Z q.2.2.1)) 1 1
    (futureBinY N p.1) (futureBinU N p.2.1) 1 1 hq hA le_rfl hy hu one_pos one_pos hY hU
    (by norm_num) (by norm_num)).1
  unfold futureBinFirst Step.pb
  dsimp only
  rw [hHit,mul_one]
  exact h

theorem future_actual_wedge_weight {E : Env} {N K : ℕ} (I : Step N) (hI : I.Inner) (back : Bool)
    (Z : Config N) (p : FutureBinIdx K) (q : FutureQuad N) (w : Config N) (r : ℝ)
    (hN : 2≤N)
    (hy : 0<I.pr E back (Z q.1) (Z q.2.2.1))
    (hu : 0<I.pu E back (Z q.1) (Z q.2.2.1))
    (hz : 0<I.pr E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2))
    (hv : 0<I.pu E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2))
    (hY : I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinY N p.1 ∧
      futureBinY N p.1≤2*I.pr E back (Z q.1) (Z q.2.2.1))
    (hU : I.pu E back (Z q.1) (Z q.2.2.1)≤futureBinU N p.2.1 ∧
      futureBinU N p.2.1≤4*I.pu E back (Z q.1) (Z q.2.2.1))
    (hZ : I.pr E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2)≤futureBinY N p.2.2.1 ∧
      futureBinY N p.2.2.1≤2*I.pr E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2))
    (hV : I.pu E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2)≤futureBinU N p.2.2.2.1 ∧
      futureBinU N p.2.2.2.1≤4*I.pu E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2))
    (hHit : futureInternalWedge
      (futureVisitMask E I.b (2*scTau N) r (20*logScale N^2) (scd N/scH N) (20*logScale N^2))
      (futureOneKernel E I.b (2*scH N) (futureBinY N p.1) (futureBinU N p.2.1) true true)
      (futureOneKernel E I.b (2*scH N) (futureBinY N p.2.2.1) (futureBinU N p.2.2.2.1) true true)
      (futureJointSameKernel E I.b (scH N) (scTau N) (futureBinY N p.1) r (futureBinU N p.2.1))
      (futureJointKernel E I.b (2*scH N) (2*scTau N) (futureBinY N p.2.2.1) r (futureBinU N p.2.2.2.1) (20*logScale N^2))
      p.2.2.2.2 q w=1) :
    I.h*I.pb E back (Z q.1) (Z q.2.2.1)*I.pb E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2)/
      I.pr E back (Z q.1) (Z q.2.2.1)≤futureBinWedge E N K I.b r p q w := by
  obtain ⟨hh,_,_,hq,_,_,_,_,_,_,_,_,_⟩ := future_step_scales N hN
  have h := (future_price_weight_bin_wide (charge N) 0 (scH N)
    (I.pr E back (Z q.1) (Z q.2.2.1)) (I.pu E back (Z q.1) (Z q.2.2.1))
    (I.pr E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2))
    (I.pu E back (Z (if p.2.2.2.2 then q.2.2.1 else q.1)) (Z q.2.2.2))
    (futureBinY N p.1) (futureBinU N p.2.1) (futureBinY N p.2.2.1) (futureBinU N p.2.2.2.1)
    hq.le le_rfl hh.le hy hu hz hv hY hU hZ hV).2
  unfold futureBinWedge Step.pb
  dsimp only
  rw [hHit,mul_one,hI.1]
  exact h
end ChaosF.Proofs
