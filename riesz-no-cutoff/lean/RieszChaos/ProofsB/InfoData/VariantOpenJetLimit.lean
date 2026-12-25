module
public import RieszChaos.ProofsB.InfoData.VariantFiniteJetLimit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology ContDiff

/-- An open-domain version of the finite jet limit, using local nested
balls. Their radii can depend on the individual parameter point;
the surviving derivative bounds do not. This permits arbitrary
finite orders without narrowing the original reserve globally. -/
theorem w1_finite_jet_limit_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : ℕ) (f : ℕ→E→F) (g : E→F) (s : Set E) (hs : IsOpen s)
    (K : ℝ) (hK : 1≤K)
    (hreg : ∀ n,ContDiffOn ℝ (m+1:ℕ) (f n) s)
    (hbd : ∀ j : ℕ,1≤j→j≤m+1→∀ n x,x∈s→‖iteratedFDeriv ℝ j (f n) x‖≤K^j)
    (hconv : TendstoUniformlyOn f g atTop s) :
    ContDiffOn ℝ m g s ∧
      (∀ j : ℕ,1≤j→j≤m→∀ x∈s,‖iteratedFDeriv ℝ j g x‖≤K^j) ∧
      ∀ j≤m,∀ x∈s,Tendsto (fun n=>iteratedFDeriv ℝ j (f n) x) atTop (𝓝 (iteratedFDeriv ℝ j g x)) := by
  have H (x : E) (hx : x∈s) : ∃ u : Set E,IsOpen u ∧ x∈u ∧
      ContDiffOn ℝ m g u ∧ (∀ j : ℕ,1≤j→j≤m→‖iteratedFDeriv ℝ j g x‖≤K^j) ∧
      ∀ j≤m,Tendsto (fun n=>iteratedFDeriv ℝ j (f n) x) atTop (𝓝 (iteratedFDeriv ℝ j g x)) := by
    obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
    let d := R/(2*((m:ℝ)+1))
    have hd : 0<d := by unfold d; positivity
    -- use a ball radius, not scalar multiplication of a set
    let U := fun j : ℕ=>ball x (d*((m+1-j:ℕ):ℝ))
    have hanti : Antitone U := by
      intro i j hij
      apply ball_subset_ball
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_left hij (m+1)) hd.le
    have hU0 : U 0⊆s := by
      apply (ball_subset_ball _).trans hball
      simp only [U,Nat.sub_zero,Nat.cast_add,Nat.cast_one,d]
      have H : (R/(2*((m:ℝ)+1)))*((m:ℝ)+1)=R/2 := by field_simp
      rw [H]; linarith
    have hbuf (j : ℕ) (y : E) (hy : y∈U (j+1)) : closedBall y d⊆U j := by
      intro z hz
      have hy' : dist y x<d*((m+1-(j+1):ℕ):ℝ) := hy
      have hz' : dist z y≤d := hz
      have hj : j<m+1 := by
        by_contra h
        have he : m+1-(j+1)=0 := by omega
        rw [he,Nat.cast_zero,mul_zero] at hy'
        exact (not_lt_of_ge dist_nonneg) hy'
      have hcast : ((m+1-j:ℕ):ℝ)=((m+1-(j+1):ℕ):ℝ)+1 := by
        exact_mod_cast (by omega : m+1-j=(m+1-(j+1))+1)
      change dist z x<d*((m+1-j:ℕ):ℝ)
      rw [hcast,mul_add,mul_one]
      linarith [dist_triangle z y x]
    have hxU : x∈U m := by
      apply mem_ball_self
      simp only [show m+1-m=1 by omega,Nat.cast_one,mul_one]
      exact hd
    obtain ⟨hc,hb,hcvg⟩ := w1_finite_jet_limit m f g U hanti
      (fun _=>isOpen_ball) (fun _=>convex_ball _ _) d hd hbuf K hK
      (fun n=>(hreg n).mono hU0) (fun j hj hjm n y hy=>hbd j hj hjm n y (hU0 hy)) (hconv.mono hU0)
    exact ⟨U m,isOpen_ball,hxU,hc,fun j hj hjm=>hb j hj hjm x hxU,
      fun j hj=>(hcvg j hj).tendsto_at hxU⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,hxu,hc,_,_⟩ := H x hx
    exact (hc.contDiffAt (hu.mem_nhds hxu)).contDiffWithinAt
  · intro j hj hjm x hx
    obtain ⟨_,_,_,_,hb,_⟩ := H x hx
    exact hb j hj hjm
  · intro j hj x hx
    obtain ⟨_,_,_,_,_,hc⟩ := H x hx
    exact hc j hj

end RieszChaos.ProofsB
