module
public import ThermalChaos.Stop.Time.Measurable

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem stop_relEnergy_tube (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (T : ℝ)
    (i j : Fin N) (hij : i≠j) :
    Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>
      relEnergy g s (liveFlow g s p.1.val p.2.val) i j) := by
  have hL := FlowProofs.fe_liveLift_on_tube g hg s N T
  have hV (k : Fin N) : Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>(liveLift g s p.1.val p.2.val k).2) :=
    continuous_snd.comp ((continuous_apply k).comp hL)
  have hD := FlowProofs.fe_distance_on_tube g hg s N T i j
  have hne (p : (Icc (0:ℝ) T) × survivalDomain g s N T) :
      distance g (liveFlow g s p.1.val p.2.val i).1.val (liveFlow g s p.1.val p.2.val j).1.val≠0 := by
    have hs := FlowProofs.fe_survives_mono g s T p.1.val p.2.val p.2.property p.1.property
    have hd := FlowProofs.live_distinct g hg s p.1.val p.2.val hs
    obtain ⟨_,_,_,_,_,_,_,hz,_,_⟩ := GreenProofs.geometry_facts_proof
    exact fun h=>hd i j hij ((hz g _ _).2.2.mp h)
  change Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>
    ‖(liveLift g s p.1.val p.2.val i).2-(liveLift g s p.1.val p.2.val j).2‖^2/4 -
    s.val*q N/distance g (liveFlow g s p.1.val p.2.val i).1.val (liveFlow g s p.1.val p.2.val j).1.val)
  exact (((hV i).sub (hV j)).norm.pow 2 |>.div_const 4).sub (continuous_const.div hD hne)

theorem stop_closed_on_tube_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g→ℝ) (M A : ℝ) (N : ℕ) (T : ℝ)
    (hL : Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>Lval g a ρ (configPos (liveFlow g s p.1.val p.2.val))))
    (hR : Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>Rval g a (configPos (liveFlow g s p.1.val p.2.val)))) :
    IsClosed {p : (Icc (0:ℝ) T) × survivalDomain g s N T | StopEvent g s a ρ M A p.1.val (liveFlow g s p.1.val p.2.val)} := by
  let X := (Icc (0:ℝ) T) × survivalDomain g s N T
  let Y := fun p : X=>liveFlow g s p.1.val p.2.val
  have hK : Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>Kfun M A p.1.val) := by unfold Kfun;fun_prop
  have h1 : IsClosed {p : X | Kfun M A p.1.val≤|Lval g a ρ (configPos (Y p))|} :=
    isClosed_le hK hL.abs
  have h2 : IsClosed {p : X | 100≤Rval g a (configPos (Y p))} :=
    isClosed_le continuous_const hR
  have hd (i j : Fin N) : Continuous (fun p : X=>pairDist g (configPos (Y p)) i j) :=
    FlowProofs.fe_distance_on_tube g hg s N T i j
  let P := fun i j : Fin N=>{p : X | pairDist g (configPos (Y p)) i j≤2*q N}
  have hP (i j : Fin N) : IsClosed (P i j) := isClosed_le (hd i j) continuous_const
  have h3 : IsClosed {p : X | TwoClosePairs g (configPos (Y p))} := by
    have he : {p : X | TwoClosePairs g (configPos (Y p))} =
      ⋃ i : Fin N,⋃ j : Fin N,⋃ k : Fin N,⋃ l : Fin N,
        ⋃ (_ : i<j),⋃ (_ : k<l),⋃ (_ : i≠k ∨ j≠l),P i j ∩ P k l := by
      ext p
      simp [TwoClosePairs,P]
      constructor
      · rintro ⟨i,j,hij,k,l,hkl,hd,h1,h2⟩
        exact ⟨i,j,h1,k,l,hd,hkl,hij,h2⟩
      · rintro ⟨i,j,h1,k,l,hd,hkl,hij,h2⟩
        exact ⟨i,j,hij,k,l,hkl,hd,h1,h2⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun j=>isClosed_iUnion_of_finite fun k=>isClosed_iUnion_of_finite fun l=>
      isClosed_iUnion_of_finite fun _=>isClosed_iUnion_of_finite fun _=>isClosed_iUnion_of_finite fun _=>(hP i j).inter (hP k l)
  have h4 : IsClosed {p : X | LowEnergy g s (Y p)} := by
    have he : {p : X | LowEnergy g s (Y p)} =
      ⋃ i : Fin N,⋃ j : Fin N,⋃ (_ : i≠j),{p : X | relEnergy g s (Y p) i j≤ -1} := by
      ext p
      simp [LowEnergy]
    rw [he]
    exact isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun j=>isClosed_iUnion_of_finite fun hij=>
      isClosed_le (stop_relEnergy_tube g hg s N T i j hij) continuous_const
  have h5 : IsClosed {p : X | CloseReach g (configPos (Y p))} := by
    have he : {p : X | CloseReach g (configPos (Y p))} =
      ⋃ i : Fin N,⋃ j : Fin N,⋃ (_ : i≠j),{p : X | pairDist g (configPos (Y p)) i j≤(q N)^2} := by
      ext p
      simp [CloseReach]
    rw [he]
    exact isClosed_iUnion_of_finite fun i=>isClosed_iUnion_of_finite fun j=>isClosed_iUnion_of_finite fun _=>
      isClosed_le (hd i j) continuous_const
  exact h1.union (h2.union (h3.union (h4.union h5)))

theorem stop_closed_slice_of (g : Geometry) (s : Sign) (a : ℝ) (ρ : Position g→ℝ) (M A : ℝ)
    {N : ℕ} (T : ℝ) (Z : Config g N) (hs : survives g s T Z)
    (hclosed : IsClosed {p : (Icc (0:ℝ) T) × survivalDomain g s N T |
      StopEvent g s a ρ M A p.1.val (liveFlow g s p.1.val p.2.val)}) :
    IsClosed {t : Icc (0:ℝ) T | StopEvent g s a ρ M A t.val (liveFlow g s t.val Z)} :=
  by
    have h : Continuous (fun _ : Icc (0:ℝ) T=>(⟨Z,hs⟩ : survivalDomain g s N T)) := continuous_const
    exact hclosed.preimage (continuous_id.prodMk h)

end ThermalChaos.StopProofs
