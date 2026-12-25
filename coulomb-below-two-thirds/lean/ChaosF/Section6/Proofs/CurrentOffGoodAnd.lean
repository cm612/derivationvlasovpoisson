module
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical ChaosF.S6
open scoped ENNReal

/-- Confidence absorbs the coefficient of a two-level intersection. -/
theorem current_two_exp {p a : ℝ} (hp : 1≤p) :
    ENNReal.ofReal (Real.exp (-(a+1)*p)) + ENNReal.ofReal (Real.exp (-(a+1)*p)) ≤
      ENNReal.ofReal (Real.exp (-a*p)) := by
  have h₂ : 2≤Real.exp p := by linarith [Real.add_one_le_exp p]
  rw [←ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have he : Real.exp (-(a+1)*p)=Real.exp (-a*p)*Real.exp (-p) := by
    rw [←Real.exp_add]; congr 1; ring
  have hp' : 2*Real.exp (-p)≤1 := by
    calc
      _ ≤ Real.exp p*Real.exp (-p) := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
      _ = 1 := by rw [←Real.exp_add]; simp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hp' (Real.exp_pos (-a*p)).le]

theorem current_four_exp {p a : ℝ} (hp : 1≤p) :
    ENNReal.ofReal (4*Real.exp (-(a+2)*p))≤ENNReal.ofReal (Real.exp (-a*p)) := by
  let x := Real.exp (-(a+2)*p)
  have h : ENNReal.ofReal x+ENNReal.ofReal x≤ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    simpa [x,add_assoc] using (current_two_exp (a:=a+1) hp)
  calc
    _ = (ENNReal.ofReal x+ENNReal.ofReal x)+(ENNReal.ofReal x+ENNReal.ofReal x) := by
      have hx : 0≤x := Real.exp_pos _ |>.le
      have he : ENNReal.ofReal x+ENNReal.ofReal x=ENNReal.ofReal (x+x) := (ENNReal.ofReal_add hx hx).symm
      rw [he,←ENNReal.ofReal_add (add_nonneg hx hx) (add_nonneg hx hx)]
      congr 1
      unfold x
      ring
    _ ≤ _ := (add_le_add h h).trans (current_two_exp hp)

/-- Intersect the two measurable offset events at both levels, keeping
the same coarse array and offsets for the two comparisons. -/
theorem current_offgood_and {F : Pred} {N : ℕ} {s a : ℝ}
    (hp : 1≤likelihoodScale N) {Q Q' : Config N→(Fin N→Pos)→Prop}
    (h : F.OffGood N s (a+1) Q) (h' : F.OffGood N s (a+1) Q') :
    F.OffGood N s a (fun Zh ξ=>Q Zh ξ ∧ Q' Zh ξ) := by
  obtain ⟨G,hGm,hG,Gh,hGhm,hGhb,hGin⟩ := h
  obtain ⟨J,hJm,hJ,Jh,hJhm,hJhb,hJin⟩ := h'
  refine ⟨G∩J,hGm.inter hJm,fun x hx=>⟨hG x hx.1,hJ x hx.2⟩,
    Gh∩Jh,hGhm.inter hJhm,?_,?_⟩
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGhb hJhb).trans (current_two_exp hp))
  · intro Zh hZh
    have he : {ξ | (Zh,ξ)∉G∩J}={ξ | (Zh,ξ)∉G}∪{ξ | (Zh,ξ)∉J} := by
      ext ξ
      simp only [mem_setOf_eq,mem_inter_iff,not_and_or,mem_union]
    rw [he]
    exact (measure_union_le _ _).trans ((add_le_add (hGin Zh hZh.1) (hJin Zh hZh.2)).trans (current_two_exp hp))

end ChaosF.Proofs
