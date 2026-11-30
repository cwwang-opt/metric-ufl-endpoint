import UFL.RegretInput
open UFL.Regret

/-! Executable checks for a truncated run and the zero-budget branch. -/

private def f (i : Fin 2) : ℚ := if i=0 then 1 else 2
private def d (j i : Fin 2) : ℚ := if j=i then 0 else 3
private def p : Data 2 2 := ⟨f,d,4,id,by intro j; fin_cases j <;> norm_num [f,d]⟩
private def s := runTR p 4 3

#guard s.weight 0 0 == 1 && s.weight 1 1 == 2
#guard s.opened 0 == 2 && s.opened 1 == 1
#guard s.assigned 0 0 == 3 && s.assigned 1 1 == 3
#guard (extract s 3).y 0 == 1 && (extract s 3).y 1 == 1
#guard fractionalCost f d (extract s 3) == 3

private def allZero := fromRaw (m:=2) (n:=2) (fun _ => 0) (fun _ _ => 0)
  (by intros; norm_num) (by intros; norm_num)
#guard allZero.y 0 == 1 && allZero.y 1 == 0
#guard allZero.x 0 0 == 1 && allZero.x 1 0 == 1
