import Std

namespace UFL.ConditioningExample

def sites := [0,1,2]
def fee (i : Nat) : Rat := 2^i
def erased (mask h i : Nat) : Bool :=
  if h=i then true else mask.testBit (2*i+(if h<i then h else h-1))

def drift (mask : Nat) : Rat := (1/8:Rat)*(sites.map (fun h =>
  fee h - (1/2:Rat)*(sites.map (fun i => if erased mask h i then fee i else 0)).sum)).sum

def bad (mask : Nat) : Bool :=
  sites.any (fun i => (sites.filter (fun h => erased mask h i)).length != 2)

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem radius : (1-(1:Rat)/(4/3))/(1/2)=1/2 := by decide +kernel
theorem conditioned_drift : drift 0=7/16 := by decide +kernel
theorem unconditional_drift : ((List.range 64).map drift).sum/64=0 := by decide +kernel
theorem wrong_degree_probability :
    (((List.range 64).filter bad).length:Rat)/64=7/8 := by decide +kernel

end UFL.ConditioningExample
