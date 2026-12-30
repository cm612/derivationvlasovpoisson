module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurCapScale
public import ChaosF.Section7.Proofs.CurReceiverScales
public import ChaosF.Section2.Proofs.ExtKernel
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section7.Proofs.CurReceiverPrefix
public import ChaosF.Section7.Proofs.CurReceiverPrimitive
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem cur_receiver_displacement {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ Cf' Cn : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hI : L.InnerL) (hCf' : 0<Cf') (hCn : 0<Cn) (Z : Config N) (i : Fin N)
    (hfar : ∀ v∈Icc L.I.a L.I.b,‖∫ s in L.I.a..v,
        (∑ k∈Finset.univ.erase i,charge N • outForce χ F.E.ζ (F.E.ε N)
          (scD N*likelihoodScale N^(1/3:ℝ)) (F.rel L.I.a Z i k s).1)-ChaosF.E F.E.f s (F.path L.I.a Z i s).1‖≤Cf'*L.I.h*(scD N*likelihoodScale N^(1/3:ℝ)))
    (hnear : (∑ k∈Finset.univ.erase i,∫ v in Icc L.I.a L.I.b,
      ‖outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k v).1 -
        outForce χ F.E.ζ (F.E.ε N) (scD N*likelihoodScale N^(1/3:ℝ)) (F.rel L.I.a Z i k v).1‖)≤Cn*L.I.h/(rCur L)^2)
    (j : Fin N) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
    ‖Tcur F L χ Z i j t‖+L.I.h*‖deriv (Tcur F L χ Z i j) t‖≤2*(Cf'+Cn+16)*dCur L := by
  have hN2 := hF.two
  have hnpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hr,hd⟩ := cur_scales_exact hN2 L hI
  let r := rCur L
  let R := scD N*likelihoodScale N^(1/3:ℝ)
  let h := L.I.h
  let q := charge N
  have hrpos : 0<r := by unfold r; rw [hr]; positivity
  have hh : 0<h := by unfold h; rw [hI.1]; exact Real.rpow_pos_of_pos hnpos _
  have hq : 0≤q := by unfold q charge; positivity
  obtain ⟨_,hrR,_,hRq,_,_,_,_⟩ := cur_receiver_scales hN2
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hnpos _
  let l := -pad/2
  let u := F.E.T+pad/2
  let W := Ioo l u
  have hW : W⊆paddedWindow F.E.T pad := fun v hv=>⟨by dsimp [W,l] at hv; linarith [hv.1,hF.env.data.pad_pos],by dsimp [W,u] at hv; linarith [hv.2,hF.env.data.pad_pos]⟩
  have hI : Icc L.I.a L.I.b⊆W := fun v hv=>⟨by dsimp [W,l]; linarith [hv.1,hF.ok.start,hL.start,hF.env.data.pad_pos],by dsimp [W,u]; linarith [hv.2,hF.ok.stop,hL.suffix,hL.stop,hF.env.data.pad_pos]⟩
  have haW := hW (hI ⟨le_rfl,hL.order⟩)
  have hpath (k : Fin N) : ContinuousOn (F.path L.I.a Z k) W := fun v hv=>
    (hF.env.flow.deriv _ haW v (hW hv) _).continuousAt.continuousWithinAt
  have hKc (d : ℝ) : Continuous (outForce χ F.E.ζ (F.E.ε N) d) := by
    have he : outForce χ F.E.ζ (F.E.ε N) d=fun x=>(1-χ (‖x‖/(d/4))) • coreForce F.E.ζ (F.E.ε N) x := by funext x; exact xt_out_factor _ _ _ _ _
    rw [he]
    exact (continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const _))).smul (pi_core_continuous hF.env.cut hε)
  let K := fun k v=>outForce χ F.E.ζ (F.E.ε N) r (F.rel L.I.a Z i k v).1
  let K₀ := fun k v=>outForce χ F.E.ζ (F.E.ε N) R (F.rel L.I.a Z i k v).1
  let E := fun v=>ChaosF.E F.E.f v (F.path L.I.a Z i v).1
  let clamp := fun v : ℝ=>min u (max l v)
  have hlu : l≤u := by dsimp [l,u]; linarith [hF.ok.start,hF.ok.stop,hF.ok.order,hF.env.data.pad_pos]
  have hclamp (v : ℝ) : clamp v∈paddedWindow F.E.T pad := by
    have hlow : l≤clamp v := le_min hlu (le_max_left _ _)
    have hhigh : clamp v≤u := min_le_left _ _
    dsimp [l] at hlow
    dsimp [u] at hhigh
    exact ⟨by linarith [hF.env.data.pad_pos],by linarith [hF.env.data.pad_pos]⟩
  have hEc := dns_reference_clamped_field hF.env.data clamp
    (continuous_const.min (continuous_const.max continuous_id)) hclamp
  have hE : ContinuousOn E W := by
    apply (hEc.continuousOn.comp (continuousOn_id.prodMk (hpath i).fst) (fun _ _=>mem_univ _)).congr
    intro v hv
    have hEq : clamp v=v := by unfold clamp; rw [max_eq_right hv.1.le,min_eq_right hv.2.le]
    simp [E,hEq]
  have hKW (k : Fin N) : ContinuousOn (K k) W := (hKc r).comp_continuousOn ((hpath i).sub (hpath k)).fst
  have hK₀W (k : Fin N) : ContinuousOn (K₀ k) W := (hKc R).comp_continuousOn ((hpath i).sub (hpath k)).fst
  let FF := fun v=>q • ∑ k∈(Finset.univ.erase i).erase j,K k v-E v
  have hsum : ContinuousOn (fun v=>∑ k∈(Finset.univ.erase i).erase j,K k v) W :=
    continuousOn_finsetSum _ fun k _=>hKW k
  have hsumq : ContinuousOn (fun v=>q • ∑ k∈(Finset.univ.erase i).erase j,K k v) W :=
    (show ContinuousOn (fun _ : ℝ=>q) W from continuousOn_const).smul hsum
  have hFF : ContinuousOn FF W := hsumq.sub hE
  have hprefix (s : ℝ) (hs : s∈Icc L.I.a L.I.b) : ‖∫ v in L.I.a..s,FF v‖≤(Cf'+Cn+16)*h*(q/r^2) := by
    have hfar' (v : ℝ) (hv : v∈Icc L.I.a L.I.b) : ‖∫ s in L.I.a..v,q • ∑ k∈Finset.univ.erase i,K₀ k s-E s‖≤Cf'*h*R := by
      unfold E K₀ q
      simp_rw [Finset.smul_sum]
      exact hfar v hv
    have H := cur_receiver_prefix L.I.a L.I.b h q (Cf'*h*R) (Cn*h/r^2) (16/r^2)
      hL.order hh.le hL.len hq (by positivity) i j K K₀ E (fun k=>(hKW k).mono hI) (fun k=>(hK₀W k).mono hI) (hE.mono hI)
      hfar' hnear (fun v _=>(xt_out_le hχ hF.env.cut hε hrpos _).2) s hs
    refine H.trans ?_
    rw [←hr] at hRq
    have H' := mul_le_mul_of_nonneg_left hRq (show 0≤Cf'*h by positivity)
    change Cf'*h*R≤Cf'*h*(q/r^2) at H'
    calc
      _ ≤ Cf'*h*(q/r^2)+q*(Cn*h/r^2)+q*h*(16/r^2) := add_le_add (add_le_add H' le_rfl) le_rfl
      _ = _ := by ring
  have H := cur_receiver_primitive hFF hL.order hI hh.le hL.len hprefix t ht
  change ‖Tcur F L χ Z i j t‖+h*‖deriv (Tcur F L χ Z i j) t‖≤_
  change ‖∫ v in L.I.a..t,(t-v) • FF v‖+h*‖deriv (fun s=>∫ v in L.I.a..s,(s-v) • FF v) t‖≤_
  refine H.trans ?_
  unfold dCur
  change _≤2*(Cf'+Cn+16)*(h^2*q/r^2)
  exact (le_of_eq (by ring))

end ChaosF.Proofs
