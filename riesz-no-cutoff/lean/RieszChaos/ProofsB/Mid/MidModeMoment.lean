module

public import RieszChaos.ProofsB.Mid.MidTupleRemove

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- A partially lifted centered kernel has variance bounded by n! times
N^(n+number of ignored coordinates). The weaker n! instead of
(n−|s|)! is harmless and avoids any cardinal arithmetic in constants. -/
theorem mid_mode_moment {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N n : ℕ} (s : Finset (Fin n)) (V : (Fin n→X)→ℝ)
    (hm : Measurable V) {B : ℝ} (hB : 0≤B) (hb : ∀ z,|V z|≤B)
    (hi : ∀ a∈s,∀ z x,V (Function.update z a x)=V z)
    (hc : ∀ a∉s,∀ z,midP μ a V z=0) :
    ∫ Z : Fin N→X,(∑ p : Fin n→Fin N,beTuple V p Z)^2 ∂(Measure.pi fun _ : Fin N=>μ)≤
      (Nat.factorial n:ℝ)*(N:ℝ)^(n+s.card)*(∫ z,V z^2 ∂(Measure.pi fun _ : Fin n=>μ)) := by
  classical
  induction n with
  | zero =>
    have hs : s=∅ := by ext a; exact Fin.elim0 a
    rw [hs,Finset.card_empty,add_zero]
    apply be_tuple_sum_sq_le hm
    · exact (integrable_const (B^2)).mono' (hm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)
    · intro a; exact Fin.elim0 a
  | succ n ih =>
    by_cases hs : s=∅
    · subst s
      rw [Finset.card_empty,add_zero]
      apply be_tuple_sum_sq_le hm
      · exact (integrable_const (B^2)).mono' (hm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)
      · intro a z; exact hc a (notMem_empty _) z
    · obtain ⟨a,ha⟩ := Finset.ne_empty_iff_nonempty.mp hs
      let x₀ := Classical.choice (nonempty_of_isProbabilityMeasure μ)
      obtain ⟨W,hWm,hWV,hW2,hWc⟩ := mid_remove_mark (μ:=μ) a V hm (hi a ha) x₀
      let s' : Finset (Fin n) := univ.filter (fun b=>a.succAbove b∈s)
      have hs' (b : Fin n) : b∈s' ↔ a.succAbove b∈s := by simp [s']
      have hcard : s'.card+1=s.card := by
        have himage : s'.image a.succAbove=s.erase a := by
          ext b
          refine Fin.succAboveCases a ?_ (fun k=>?_) b
          · simp [Fin.succAbove_ne]
          · simp [Finset.mem_image,hs',Fin.succAbove_ne, (Fin.succAbove_right_injective (p:=a)).eq_iff]
        have H := Finset.card_image_of_injective s' (Fin.succAbove_right_injective (p:=a))
        rw [himage] at H
        have H' := Finset.card_erase_add_one ha
        omega
      have hback (z : Fin n→X) : W z=V ((beSplit a).symm (x₀,z)) := by
        rw [hWV]
        congr 1
        funext b
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hWb (z : Fin n→X) : |W z|≤B := by rw [hback]; exact hb _
      have hWi (b : Fin n) (hb' : b∈s') (z : Fin n→X) (x : X) :
          W (Function.update z b x)=W z := by
        rw [hback,hback]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_update]
        exact hi _ ((hs' b).mp hb') _ _
      have hWc' (b : Fin n) (hb' : b∉s') : ∀ z,midP μ b W z=0 :=
        hWc b (hc _ (fun h=>hb' ((hs' b).mpr h)))
      have H := ih s' W hWm hWb hWi hWc'
      have hVeq : V=fun z=>W (fun b=>z (a.succAbove b)) := funext hWV
      conv_lhs => rw [hVeq]
      simp_rw [mid_tuple_remove,mul_pow,integral_const_mul]
      rw [hW2]
      refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans ?_
      have hcount : ((N-n:ℕ):ℝ)≤(N:ℝ) := by exact_mod_cast Nat.sub_le N n
      have hcount2 := pow_le_pow_left₀ (show (0:ℝ)≤(N-n:ℕ) by positivity) hcount 2
      have hfactor : (Nat.factorial n:ℝ)≤((n+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
      have hnonneg : 0≤∫ z,W z^2 ∂(Measure.pi fun _ : Fin n=>μ) := integral_nonneg (fun _=>sq_nonneg _)
      calc
        _ ≤ (N:ℝ)^2*((Nat.factorial n:ℝ)*(N:ℝ)^(n+s'.card)*(∫ z,W z^2 ∂(Measure.pi fun _ : Fin n=>μ))) :=
          mul_le_mul_of_nonneg_right hcount2 (by positivity)
        _ ≤ (N:ℝ)^2*((Nat.factorial (n+1):ℝ)*(N:ℝ)^(n+s'.card)*(∫ z,W z^2 ∂(Measure.pi fun _ : Fin n=>μ))) := by gcongr
        _ = _ := by
          have hexp : n+1+s.card=2+(n+s'.card) := by omega
          rw [hexp,pow_add]
          ring

end RieszChaos.ProofsB
