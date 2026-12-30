module
public import RieszChaos.ProofsB.InfoData.AffinityProductRate
public import RieszChaos.ProofsB.InfoData.AffinityProductMoment

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Finset
open scoped ENNReal Topology

/-- Continuous global-in-time extension of the actual reference on
the closed time strip; freezing only the outside times. -/
noncomputable def w1_clampedQ (T : ℝ) (choice : FixedQChoice) (f : ℝ→Phase→ℝ)
    (N : ℕ) (t : ℝ) := fixedQ choice f N (max 0 (min T t))

theorem w1_clampedQ_eq {T : ℝ} (choice : FixedQChoice) (f : ℝ→Phase→ℝ)
    (N : ℕ) {t : ℝ} (ht : t∈fixedTimeInterval T) :
    w1_clampedQ T choice f N t=fixedQ choice f N t := by
  unfold w1_clampedQ
  rw [min_eq_right ht.2,max_eq_right ht.1]

theorem w1_clampedQ_continuous {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) (N : ℕ) :
    Continuous (fun p : ℝ×Phase=>w1_clampedQ T choice (fixedDatumProfile x) N p.1 p.2) := by
  let κ := fun p : ℝ×Phase=>(max 0 (min T p.1),p.2)
  have hκ : Continuous κ := (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hmap : MapsTo κ univ (fixedTimeInterval T×ˢ (univ : Set Phase)) := by
    intro p _
    exact ⟨⟨le_max_left _ _,max_le hx.hT.le (min_le_left _ _)⟩,mem_univ _⟩
  have hf := continuousOn_univ.mp (hx.classical.contDiffOn.continuousOn.comp hκ.continuousOn hmap)
  cases choice with
  | pure => exact hf
  | mixture =>
    exact (continuous_const.mul hf).add (continuous_const.mul (fixedW_continuous.comp continuous_snd))

theorem w1_fixedQ_positive {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x)
    (choice : FixedQChoice) {N : ℕ} (hN : 1≤N) {t : ℝ} (ht : t∈fixedTimeInterval T) (z : Phase) :
    0<fixedQ choice (fixedDatumProfile x) N t z := by
  cases choice with
  | pure => exact hx.positive t ht z
  | mixture =>
    rw [fixedQ_mixture]
    have hb : 0<(N:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0<N by omega))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (one_sub_inv_nat_nonneg N) (hx.positive t ht z).le) (mul_pos hb (fixedW_pos z))

/-- The exact density derivative along the finite particle flow is bounded
pointwise by the reference density times the pair-force budget. -/
theorem w1_fixedQ_product_path_budget {T : ℝ} {x : FixedDatumRaw} (hx : IsFiniteFixedDatum 1 T x) :
    ∃ C : ℝ,0≤C ∧ ∀ (choice : FixedQChoice) (N : ℕ) (Z : Config N) (t : ℝ),
      1≤N → IsCollisionFree Z → t∈Ioo 0 T →
      ∃ d : ℝ,HasDerivAt (fun s=>productDensity (fixedQ choice (fixedDatumProfile x) N s)
        (fixedDatumFlows x N s Z)) d t ∧
        |d|≤C*productDensity (fixedQ choice (fixedDatumProfile x) N t)
          (fixedDatumFlows x N t Z)*w1_forceBudget N (fixedDatumFlows x N t Z) := by
  obtain ⟨Cₛ,hCₛ,hscore⟩ := hx.score_boundedLipschitz.bounded
  obtain ⟨Cₑ,hCₑ,hfield⟩ := hx.field_boundedLipschitz.bounded
  let C := (Cₛ+8)*(1+Cₑ)
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro choice N Z t hN hZ ht
  let S := fixedDatumFlows x N
  let f := fixedDatumProfile x
  let q := fun i : Fin N=>fun s=>fixedQ choice f N s (S s Z i)
  let A := fun i=>rieszAcceleration 2 (S t Z) i
  have hs := (hx.flows N).deriv t Z hZ
  have hp (i : Fin N) : 0<q i t := w1_fixedQ_positive hx choice hN ⟨ht.1.le,ht.2.le⟩ _
  choose d hd hdb using fun i : Fin N=>w1_fixedQ_path_rate hx choice N
    (fun s=>S s Z i) t ht (A i) (hasDerivAt_pi.mp hs i)
  let r := fun i=>d i/(q i t)
  have hr (i : Fin N) : HasDerivAt (q i) (q i t*r i) t := by
    have H := hd i
    change HasDerivAt (q i) (d i) t at H
    exact H.congr_deriv (by dsimp [r]; field_simp [(hp i).ne'])
  have hb (i : Fin N) : |r i|≤C*(1+‖A i‖) := by
    unfold r
    rw [abs_div,abs_of_pos (hp i)]
    apply (div_le_iff₀ (hp i)).2
    have H := hdb i
    change |d i|≤q i t*((‖velocityScore f t (S t Z i)‖+8)*
      (1+‖rieszField 2 f t (position (S t Z i))‖+‖A i‖)) at H
    refine H.trans ?_
    rw [mul_comm _ (q i t)]
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    have hs' : ‖velocityScore f t (S t Z i)‖≤Cₛ := hscore t ⟨ht.1.le,ht.2.le⟩ _
    have he : ‖rieszField 2 f t (position (S t Z i))‖≤Cₑ := hfield t ⟨ht.1.le,ht.2.le⟩ _
    have h1 : ‖velocityScore f t (S t Z i)‖+8≤Cₛ+8 := by linarith
    have h2 : 1+‖rieszField 2 f t (position (S t Z i))‖+‖A i‖≤(1+Cₑ)*(1+‖A i‖) := by
      nlinarith [norm_nonneg (A i)]
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by unfold C; ring)
  have hprod := w1_product_relative_deriv univ q r t (fun i _=>hr i)
  let P := ∏ i : Fin N,q i t
  have hP : 0≤P := prod_nonneg fun i _=>(hp i).le
  refine ⟨P*(∑ i,r i),hprod,?_⟩
  change |P*(∑ i,r i)|≤C*P*w1_forceBudget N (S t Z)
  rw [abs_mul,abs_of_nonneg hP]
  have hsum : |∑ i : Fin N,r i|≤C*w1_forceBudget N (S t Z) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin N,C*(1+‖A i‖) := Finset.sum_le_sum fun i _=>hb i
      _ = C*((N:ℝ)+∑ i : Fin N,‖A i‖) := by rw [←Finset.mul_sum,Finset.sum_add_distrib]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (w1_accel_budget N (S t Z)) hC
  exact (mul_le_mul_of_nonneg_left hsum hP).trans_eq (by ring)

end RieszChaos.ProofsB
