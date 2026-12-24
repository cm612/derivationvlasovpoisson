module
public import ThermalChaos.Infra.Flow.Symmetry

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal Function

/-- FD10 with exactly the regularized force and distance library inputs.
Countably many strictly separated patches cover the surviving set;
disjointify them before passing to image measure. This does not assume
the different regularized flows have monotone patch sets. -/
theorem fd_lift_volume_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (A : Set (LiftConfig N)) (hA : MeasurableSet A) (hAD : ∀ Z ∈ A, liftSurvives g s t Z)
    (hreg : ∀ ρ : ℝ,0<ρ→∃ (L : NNReal) (a : (Fin N→Pos)→(Fin N→Pos)),LipschitzWith L a ∧
      ∀ Z : LiftConfig N,(∀ i j : Fin N,i≠j→ρ≤distance g (Z i).1 (Z j).1) →
        ∀ i,a (fun k=>(Z k).1) i=particleAcceleration g s Z i)
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hz : ∀ x y,distance g x y=0↔x-y∈singularSet g) :
    MeasurableSet (liftFlow g s t '' A) ∧ volume (liftFlow g s t '' A) = volume A := by
  let ρ := fun n : ℕ=>(1:ℝ)/(n+1)
  have hρ (n : ℕ) : 0<ρ n := by unfold ρ;positivity
  choose L a ha hag using fun n : ℕ=>hreg (ρ n) (hρ n)
  choose Φ hΦc hΦ0 hΦd hΦmp hΦinv using fun n : ℕ=>fd_reg_flow (L n) (a n) (ha n)
  let P := fun n=>A∩{Z : LiftConfig N | SepOn g (ρ n) t (fun u=>Φ n u Z)}
  have hP (n : ℕ) : MeasurableSet (P n) :=
    hA.inter ((fd_patch_open g (ρ n) t (Φ n) (hΦc n) hc).measurableSet)
  have hcover : A=⋃ n,P n := by
    ext Z
    constructor
    · intro hZ
      obtain ⟨_,S,hS,γ,hγ⟩ := hAD Z hZ
      obtain ⟨r,hr,hsep⟩ := fd_exhaust_of g hg s Z S t γ hγ ht hS hc hz
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
      have hsepn : SepOn g (ρ n) t γ := fun u hu i j hij=>hn.trans (hsep u hu i j hij)
      have he := fd_regular_agreement g s (ρ n) (L n) (a n) (ha n) (hag n) (Φ n) (hΦ0 n) (hΦd n) Z S t γ hγ ht hS.le hsepn
      refine mem_iUnion.mpr ⟨n,hZ,?_⟩
      intro u hu i j hij
      dsimp only
      rw [←he u hu]
      exact hsepn u hu i j hij
    · intro hZ
      obtain ⟨n,hn⟩ := mem_iUnion.mp hZ
      exact hn.1
  let B := disjointed P
  have hBsub (n : ℕ) : B n⊆P n := disjointed_subset _ _
  have hBm (n : ℕ) : MeasurableSet (B n) := MeasurableSet.disjointed hP n
  have hBd : Pairwise (Disjoint on B) := disjoint_disjointed P
  have hAB : A=⋃ n,B n := hcover.trans iUnion_disjointed.symm
  have hEq (n : ℕ) : EqOn (liftFlow g s t) (Φ n t) (B n) := by
    intro Z hZ
    exact (fd_patch_agreement g hg s (ρ n) (hρ n) (L n) (a n) (ha n) (hag n) (Φ n) (hΦ0 n) (hΦd n)
      Z t t ⟨ht,le_rfl⟩ (hBsub n hZ).2 hc hz).2
  have hImg (n : ℕ) : liftFlow g s t '' B n=(Φ n (-t)) ⁻¹' B n := by
    rw [(hEq n).image_eq]
    ext Y
    constructor
    · rintro ⟨X,hX,rfl⟩
      rw [mem_preimage,hΦinv n t X]
      exact hX
    · intro hY
      refine ⟨Φ n (-t) Y,hY,?_⟩
      have hh := hΦinv n (-t) Y
      rwa [neg_neg] at hh
  have hm (n : ℕ) : MeasurableSet (liftFlow g s t '' B n) := by
    rw [hImg]
    exact (hBm n).preimage (hΦmp n (-t)).measurable
  have hmeasure (n : ℕ) : volume (liftFlow g s t '' B n)=volume (B n) := by
    rw [hImg,(hΦmp n (-t)).measure_preimage (hBm n).nullMeasurableSet]
  have hdis : Pairwise (Disjoint on (fun n=>liftFlow g s t '' B n)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro Y ⟨X,hX,heX⟩ ⟨Z,hZ,heZ⟩
    have hXZ := fd_lift_injOn g hg s N t ht (hAD X (hBsub i hX).1) (hAD Z (hBsub j hZ).1) (heX.trans heZ.symm)
    exact (Set.disjoint_left.mp (hBd hij) hX (hXZ.symm ▸ hZ))
  have he : liftFlow g s t '' A=⋃ n,liftFlow g s t '' B n := by rw [hAB,Set.image_iUnion]
  refine ⟨he ▸ MeasurableSet.iUnion hm,?_⟩
  rw [he,measure_iUnion hdis hm]
  simp_rw [hmeasure]
  rw [hAB,measure_iUnion hBd hBm]

end ThermalChaos.FlowProofs
