module

public import RieszChaos.ProofsB.CutM1.CrudeMainTrial
public import RieszChaos.ProofsB.Cut.CutPathMeas
public import RieszChaos.ProofsB.Cut.CutRegularity
public import RieszChaos.ProofsB.Cut.TrpSection
public import RieszChaos.ProofsB.S11.GoodComplement.Crude5

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_measurable_comp_continuousOn {X Y E : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    {f : Y → E} {S : Set Y} (hS : MeasurableSet S) (hf : ContinuousOn f S)
    {g : X → Y} (hg : Measurable g) (hm : ∀ x, g x ∈ S) :
    Measurable (fun x => f (g x)) := by
  let g' : X → S := fun x => ⟨g x, hm x⟩
  have hg' : Measurable g' := hg.subtype_mk
  have hf' : Continuous (S.domRestrict f) := hf.domRestrict
  have hcomp : Measurable (fun x => S.domRestrict f (g' x)) := hf'.measurable.comp hg'
  simpa [Set.domRestrict, g'] using hcomp

lemma m1_meas_independent {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    {N : ℕ} (k : Fin N) :
    Measurable (fun p : ℝ × (ℝ × Config N) => independentPath Φ p.2.1 p.1 (p.2.2 k)) :=
  hΦ.comp (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
    (measurable_fst.comp measurable_snd) |>.prodMk
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))

lemma m1_meas_relativeQ {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    {N : ℕ} (l : ℝ) {X : Type*} [MeasurableSpace X] {A B : X → Phase}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun p : X =>
      predictionQ α χ row N l (position (A p - B p)) (velocity (A p - B p))) :=
  (measurable_predictionQ hχ row N l).comp
    ((measurable_fst.comp (hA.sub hB)).prodMk (measurable_snd.comp (hA.sub hB)))

lemma m1_meas_background {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n N : ℕ) (i j : Fin N) :
    ∀ (t : ℕ) (kk : Fin N),
      Measurable (fun p : ℝ × (ℝ × Config N) =>
        backgroundPath α χ row Φ n p.2.1 N i j t kk p.1 p.2.2) := by
  intro t
  induction t with
  | zero =>
    intro kk
    simpa only [backgroundPath] using m1_meas_independent hΦ kk
  | succ t ih =>
    intro kk
    by_cases hk : kk = i ∨ kk = j
    · simpa only [backgroundPath, dite_eq_left hk] using m1_meas_independent hΦ kk
    · simp only [backgroundPath, dite_eq_right hk]
      refine measurable_integralUpdate (fun u (x : ℝ × Config N) =>
        ((N : ℝ)⁻¹) • ∑ l ∈ (predictionIndexSet i j).erase kk,
          predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row Φ n x.1 N i j t kk u x.2 -
              backgroundPath α χ row Φ n x.1 N i j t l u x.2))
            (velocity (backgroundPath α χ row Φ n x.1 N i j t kk u x.2 -
              backgroundPath α χ row Φ n x.1 N i j t l u x.2)))
        ?_ (fun x : ℝ × Config N => x.2 kk) ?_
      · refine Measurable.const_smul (Finset.measurable_fun_sum _ fun l _ => ?_) ((N : ℝ)⁻¹)
        exact m1_meas_relativeQ (α := α) (χ := χ) hχ (row := row) (N := N) _ (ih kk) (ih l)
      · exact (measurable_pi_apply kk).comp measurable_snd

lemma m1_meas_tested {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n N : ℕ) (i j : Fin N) (start : Fin N) :
    ∀ t : ℕ, Measurable (fun p : ℝ × (ℝ × Config N) =>
      testedPath α χ row Φ n p.2.1 N i j start t p.1 p.2.2) := by
  intro t
  induction t with
  | zero =>
    simpa only [testedPath] using m1_meas_independent hΦ start
  | succ t ih =>
    simp only [testedPath]
    refine measurable_integralUpdate (fun u (x : ℝ × Config N) =>
      ((N : ℝ)⁻¹) • ∑ l ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n x.1 N i j start t u x.2 -
            backgroundPath α χ row Φ n x.1 N i j n l u x.2))
          (velocity (testedPath α χ row Φ n x.1 N i j start t u x.2 -
            backgroundPath α χ row Φ n x.1 N i j n l u x.2)))
      ?_ (fun x : ℝ × Config N => x.2 start) ?_
    · refine Measurable.const_smul (Finset.measurable_fun_sum _ fun l _ => ?_) ((N : ℝ)⁻¹)
      exact m1_meas_relativeQ (α := α) (χ := χ) hχ (row := row) (N := N) _
        ih (m1_meas_background (α := α) (χ := χ) hχ (row := row) hΦ n N i j n l)
    · exact (measurable_pi_apply start).comp measurable_snd

lemma m1_meas_tested_fixed_s (D : CutTrial) (s : ℝ) (n : ℕ) {N : ℕ} (i j : Fin N)
    (start : Fin N) (t : ℕ) :
    Measurable (fun p : ℝ × Config N =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start t p.1 p.2) := by
  have h := m1_meas_tested (α := D.α) (χ := D.χ) (row := D.row) D.hχ
    D.flow.measurable n N i j start t
  have hmap : Measurable (fun p : ℝ × Config N => (p.1, (s, p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact h.comp hmap

lemma m1_meas_background_fixed_s (D : CutTrial) (s : ℝ) (n : ℕ) {N : ℕ} (i j : Fin N)
    (t : ℕ) (k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t k p.1 p.2) := by
  have h := m1_meas_background (α := D.α) (χ := D.χ) (row := D.row) D.hχ
    D.flow.measurable n N i j t k
  have hmap : Measurable (fun p : ℝ × Config N => (p.1, (s, p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact h.comp hmap

lemma m1_hasDerivAt_independentPath_all (D : CutTrial) (s : ℝ) (z : Phase) (u : ℝ) :
    HasDerivAt (fun r : ℝ => independentPath D.flow.Φ s r z)
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) (s + u)
        (independentPath D.flow.Φ s u z)) u := by
  have hder := D.clamped.deriv s z (s + u)
  have hshift : HasDerivAt (fun r : ℝ => s + r) 1 u :=
    (hasDerivAt_id u).const_add s
  have hcomp := hder.scomp u hshift
  have hfun : ((fun r => D.flow.Φ r s z) ∘ fun r => s + r) =
      fun r : ℝ => independentPath D.flow.Φ s r z := by
    funext r
    simp [Function.comp, independentPath]
  rw [hfun] at hcomp
  convert hcomp using 1
  simp [independentPath]

lemma m1_continuous_independentPath (D : CutTrial) (s : ℝ) (z : Phase) :
    Continuous (fun r : ℝ => independentPath D.flow.Φ s r z) :=
  continuous_iff_continuousAt.mpr fun u =>
    (m1_hasDerivAt_independentPath_all D s z u).continuousAt

lemma m1_continuous_integralUpdate {rhs : ℝ → Pos} {z0 : Phase} (hrhs : Continuous rhs) :
    Continuous (fun u : ℝ => integralUpdate rhs z0 u) := by
  have hV : Continuous (fun u : ℝ => velocity z0 + ∫ r in (0 : ℝ)..u, rhs r) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hrhs.intervalIntegrable a b) 0)
  have hInner : Continuous (fun r : ℝ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs q) := hV
  have hX : Continuous (fun u : ℝ => position z0 +
      ∫ r in (0 : ℝ)..u, (velocity z0 + ∫ q in (0 : ℝ)..r, rhs q)) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hInner.intervalIntegrable a b) 0)
  exact hX.prodMk hV

lemma m1_continuous_backgroundPath (D : CutTrial) (s : ℝ) (N : ℕ) (i j : Fin N) (n : ℕ)
    (Z : Config N) :
    ∀ (t : ℕ) (kk : Fin N),
      Continuous (fun r : ℝ => backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t kk r Z) := by
  intro t
  induction t with
  | zero =>
    intro kk
    simpa only [backgroundPath] using m1_continuous_independentPath D s (Z kk)
  | succ t ih =>
    intro kk
    by_cases hk : kk = i ∨ kk = j
    · simpa only [backgroundPath, dite_eq_left hk] using
        m1_continuous_independentPath D s (Z kk)
    · have hrhs : Continuous (fun r : ℝ => ((N : ℝ)⁻¹) •
          ∑ l ∈ (predictionIndexSet i j).erase kk,
            predictionQ D.α D.χ D.row N
              (if t + 1 = n then signBPrime D.row N else signB D.row N)
              (position (backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t kk r Z -
                backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t l r Z))
              (velocity (backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t kk r Z -
                backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t l r Z))) := by
        refine (continuous_finsetSum _ fun l _ => ?_).const_smul ((N : ℝ)⁻¹)
        have hQ := continuous_predictionQ (α := D.α) D.hχ D.row N
          (if t + 1 = n then signBPrime D.row N else signB D.row N)
        have hsub : Continuous (fun r : ℝ =>
            backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t kk r Z -
              backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t l r Z) :=
          (ih kk).sub (ih l)
        exact hQ.comp (hsub.fst.prodMk hsub.snd)
      have hcont := m1_continuous_integralUpdate (z0 := Z kk) hrhs
      have hfun : (fun r : ℝ => backgroundPath D.α D.χ D.row D.flow.Φ n s N i j (t + 1) kk r Z) =
          fun v : ℝ => integralUpdate (fun r => ((N : ℝ)⁻¹) •
            ∑ l ∈ (predictionIndexSet i j).erase kk,
              predictionQ D.α D.χ D.row N
                (if t + 1 = n then signBPrime D.row N else signB D.row N)
                (position (backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t kk r Z -
                  backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t l r Z))
                (velocity (backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t kk r Z -
                  backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t l r Z)))
            (Z kk) v := by
        funext v
        simp only [backgroundPath, dite_eq_right hk]
      rw [hfun]
      exact hcont

lemma m1_continuous_testedPath_and_rhs (D : CutTrial) (s : ℝ) (N : ℕ) (i j : Fin N)
    (start : Fin N) (n : ℕ) (Z : Config N) :
    (∀ t : ℕ, Continuous (fun r : ℝ =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start t r Z)) ∧
    (∀ t : ℕ, Continuous (fun r : ℝ =>
      testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z r)) := by
  have hbg : ∀ l : Fin N, Continuous (fun r : ℝ =>
      backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n l r Z) :=
    fun l => m1_continuous_backgroundPath D s N i j n Z n l
  have hT : ∀ t : ℕ, Continuous (fun r : ℝ =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start t r Z) := by
    intro t
    induction t with
    | zero => simpa only [testedPath] using m1_continuous_independentPath D s (Z start)
    | succ t ih =>
      have hrhs : Continuous (fun r : ℝ =>
          testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z r) := by
        refine (continuous_finsetSum _ fun l _ => ?_).const_smul ((N : ℝ)⁻¹)
        have hQ := continuous_predictionQ (α := D.α) D.hχ D.row N (signB D.row N)
        have hsub : Continuous (fun r : ℝ =>
            testedPath D.α D.χ D.row D.flow.Φ n s N i j start t r Z -
              backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n l r Z) :=
          ih.sub (hbg l)
        exact hQ.comp (hsub.fst.prodMk hsub.snd)
      have hcont := m1_continuous_integralUpdate (z0 := Z start) hrhs
      have hfun : (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) r Z) =
          fun v : ℝ => integralUpdate
            (fun r => testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z r)
            (Z start) v := rfl
      rw [hfun]
      exact hcont
  refine ⟨hT, fun t => ?_⟩
  refine (continuous_finsetSum _ fun l _ => ?_).const_smul ((N : ℝ)⁻¹)
  have hQ := continuous_predictionQ (α := D.α) D.hχ D.row N (signB D.row N)
  have hsub : Continuous (fun r : ℝ =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start t r Z -
        backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n l r Z) :=
    (hT t).sub (hbg l)
  exact hQ.comp (hsub.fst.prodMk hsub.snd)

lemma m1_hasDerivAt_testedPath_zero_all (D : CutTrial) (s : ℝ) (N : ℕ) (i j : Fin N)
    (start : Fin N) (n : ℕ) (Z : Config N) (u : ℝ) :
    HasDerivAt (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start 0 r Z)
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g) (s + u)
        (independentPath D.flow.Φ s u (Z start))) u := by
  have h := m1_hasDerivAt_independentPath_all D s (Z start) u
  simpa only [testedPath] using h

lemma m1_hasDerivAt_testedPath_succ_all (D : CutTrial) (s : ℝ) (N : ℕ) (i j : Fin N)
    (start : Fin N) (n : ℕ) (Z : Config N) (t : ℕ) (u : ℝ) :
    HasDerivAt (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) r Z)
      (velocity (testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) u Z),
        testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z u) u := by
  have hrhs := (m1_continuous_testedPath_and_rhs D s N i j start n Z).2 t
  have hG : Continuous (fun q : ℝ => velocity (Z start) +
      ∫ r in (0 : ℝ)..q, testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z r) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b => hrhs.intervalIntegrable a b) 0)
  have hd := hasDerivAt_integralUpdate
    (rhs := testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z)
    (z0 := Z start) (u := u) (hrhs.intervalIntegrable 0 u)
    (hG.intervalIntegrable 0 u) hrhs.continuousAt hG.continuousAt
    (hrhs.stronglyMeasurableAtFilter volume (𝓝 u))
    (hG.stronglyMeasurableAtFilter volume (𝓝 u))
  have hfun : (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) r Z) =
      fun v : ℝ => integralUpdate (testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z)
        (Z start) v := rfl
  rw [← hfun] at hd
  have hv : velocity (integralUpdate (testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t Z)
      (Z start) u) =
      velocity (testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) u Z) := rfl
  rw [hv] at hd
  simpa using hd

lemma m1_meas_tested_swap (D : CutTrial) (s : ℝ) (n : ℕ) {N : ℕ} (i j : Fin N)
    (start : Fin N) (t : ℕ) :
    Measurable (fun p : Config N × ℝ =>
      testedPath D.α D.χ D.row D.flow.Φ n s N i j start t p.2 p.1) := by
  have h0 := m1_meas_tested_fixed_s D s n i j start t
  exact h0.comp measurable_swap

lemma m1_meas_background_swap (D : CutTrial) (s : ℝ) (n : ℕ) {N : ℕ} (i j : Fin N)
    (t : ℕ) (k : Fin N) :
    Measurable (fun p : Config N × ℝ =>
      backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t k p.2 p.1) := by
  have h0 := m1_meas_background_fixed_s D s n i j t k
  exact h0.comp measurable_swap

set_option maxHeartbeats 700000 in
lemma m1_measurable_deriv_testedPath_joint (D : CutTrial)
    (hfield : ContinuousOn (fun p : ℝ × Pos => rieszField D.α D.g p.1 p.2)
      (profileTimeInterval D.T ×ˢ (Set.univ : Set Pos)))
    (s : ℝ) (n : ℕ) {N : ℕ} (i j : Fin N) (start : Fin N) :
    ∀ t : ℕ, Measurable (fun p : Config N × ℝ =>
      deriv (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start t r p.1) p.2) := by
  intro t
  have hind : Measurable (fun p : Config N × ℝ =>
      independentPath D.flow.Φ s p.2 (p.1 start)) := by
    have hmap : Measurable (fun p : Config N × ℝ =>
        ((s + p.2, s), p.1 start)) :=
      ((measurable_const.add measurable_snd).prodMk measurable_const).prodMk
        ((measurable_pi_apply start).comp measurable_fst)
    exact D.flow.measurable.comp hmap
  cases t with
  | zero =>
    have hfun : (fun p : Config N × ℝ =>
        deriv (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start 0 r p.1) p.2) =
        fun p : Config N × ℝ => CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)
          (s + p.2) (independentPath D.flow.Φ s p.2 (p.1 start)) := by
      funext p
      exact (m1_hasDerivAt_testedPath_zero_all D s N i j start n p.1 p.2).deriv
    rw [hfun]
    have hvel : Measurable (fun p : Config N × ℝ =>
        velocity (independentPath D.flow.Φ s p.2 (p.1 start))) :=
      continuous_snd.measurable.comp hind
    have hfieldM : Measurable (fun p : Config N × ℝ =>
        flowClampedRieszField D.α D.T D.g (s + p.2)
          (position (independentPath D.flow.Φ s p.2 (p.1 start)))) := by
      unfold flowClampedRieszField
      have hg : Measurable (fun p : Config N × ℝ =>
          (flowClamp D.T (s + p.2),
            position (independentPath D.flow.Φ s p.2 (p.1 start)))) :=
        ((continuous_flowClamp D.T).measurable.comp
            (measurable_const.add measurable_snd)).prodMk
          (continuous_fst.measurable.comp hind)
      have hmaps : ∀ p : Config N × ℝ,
          (flowClamp D.T (s + p.2),
            position (independentPath D.flow.Φ s p.2 (p.1 start))) ∈
              profileTimeInterval D.T ×ˢ (Set.univ : Set Pos) :=
        fun p => ⟨flowClamp_mem D.hT (s + p.2), mem_univ _⟩
      exact m1_measurable_comp_continuousOn (measurableSet_Icc.prod MeasurableSet.univ)
        hfield hg hmaps
    exact hvel.prodMk hfieldM
  | succ t =>
    have hfun : (fun p : Config N × ℝ =>
        deriv (fun r : ℝ => testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) r p.1) p.2) =
        fun p : Config N × ℝ =>
          (velocity (testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) p.2 p.1),
            testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t p.1 p.2) := by
      funext p
      exact (m1_hasDerivAt_testedPath_succ_all D s N i j start n p.1 t p.2).deriv
    rw [hfun]
    have hT : Measurable (fun p : Config N × ℝ =>
        testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) p.2 p.1) :=
      m1_meas_tested_swap D s n i j start (t + 1)
    have hvel : Measurable (fun p : Config N × ℝ =>
        velocity (testedPath D.α D.χ D.row D.flow.Φ n s N i j start (t + 1) p.2 p.1)) :=
      continuous_snd.measurable.comp hT
    have hB : ∀ l : Fin N, Measurable (fun p : Config N × ℝ =>
        backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n l p.2 p.1) :=
      fun l => m1_meas_background_swap D s n i j n l
    have hrhs : Measurable (fun p : Config N × ℝ =>
        testedRhs D.α D.χ D.row D.flow.Φ n s N i j start t p.1 p.2) := by
      unfold testedRhs
      refine (Finset.measurable_fun_sum _ fun l _ => ?_).const_smul ((N : ℝ)⁻¹)
      have hrel : Measurable (fun p : Config N × ℝ =>
          testedPath D.α D.χ D.row D.flow.Φ n s N i j start t p.2 p.1 -
            backgroundPath D.α D.χ D.row D.flow.Φ n s N i j n l p.2 p.1) :=
        (m1_meas_tested_swap D s n i j start t).sub (hB l)
      exact (measurable_predictionQ D.hχ D.row N (signB D.row N)).comp
        ((continuous_fst.measurable.comp hrel).prodMk (continuous_snd.measurable.comp hrel))
    exact hvel.prodMk hrhs

end RieszChaos.ProofsB.CutM1
