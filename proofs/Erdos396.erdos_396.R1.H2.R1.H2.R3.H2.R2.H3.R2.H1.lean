import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2
-- Credit: @azmiozgen
-- Proof: a prime dividing a falling factorial divides one of its factors (induction on k).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro n k p hp
  induction k with
  | zero =>
    intro h
    rw [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    intro h
    rw [Nat.descFactorial_succ] at h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, by omega, hd⟩
