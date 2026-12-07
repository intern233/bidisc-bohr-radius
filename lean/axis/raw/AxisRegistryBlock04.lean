import AxisRegistryBase
import AxisRawProof04
import LayerChecks04
import LayerGates04
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw.Batch04
def entry0 : Entry := ⟨394714280104176425541566464,395318743013983740128919552,74452660879946982119228,21813509167297061308118624,129779249188281655593753186,1384293811500143471803216,controls[0]?.getD #[],stat0⟩
theorem verified0 : entry0.Verified := ⟨row0,stat0_valid,gap0,fun _ => error0⟩
def entry1 : Entry := ⟨395318743013983740128919552,395923205923791054716272640,56931384505366413459616,21813193623718398297724225,128394201259569205392910651,1387697837382542269279824,controls[1]?.getD #[],stat1⟩
theorem verified1 : entry1.Verified := ⟨row1,stat1_valid,gap1,fun _ => error1⟩
def entry2 : Entry := ⟨395923205923791054716272640,396527668833598369303625728,39662078763909645368831,21812775578727788786153046,127016225655169643667439682,1391117920904419710987007,controls[2]?.getD #[],stat2⟩
theorem verified2 : entry2.Verified := ⟨row2,stat2_valid,gap2,fun _ => error2⟩
def entry3 : Entry := ⟨396527668833598369303625728,397132131743405683890978816,22644172197099631996631,21812255187010022911750729,125640226943551380415900466,1394554153294531760623477,controls[3]?.getD #[],stat3⟩
theorem verified3 : entry3.Verified := ⟨row3,stat3_valid,gap3,fun _ => error3⟩
def entry4 : Entry := ⟨397132131743405683890978816,397736594653212998478331904,5876273483604994208454,21811632603904040376506479,124266109174548857535919014,1398006626418698422248274,controls[4]?.getD #[],stat4⟩
theorem verified4 : entry4.Verified := ⟨row4,stat4_valid,gap4,fun _ => error4⟩
def entry5 : Entry := ⟨397736594653212998478331904,398038826108116655772008448,277163359864844160099017,0,0,0,controls[5]?.getD #[],stat5⟩
theorem verified5 : entry5.Verified := ⟨row5,stat5_valid,gap5,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry6 : Entry := ⟨398038826108116655772008448,398341057563020313065684992,269012892161312140585506,0,0,0,controls[6]?.getD #[],stat6⟩
theorem verified6 : entry6.Verified := ⟨row6,stat6_valid,gap6,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry7 : Entry := ⟨398341057563020313065684992,398643289017923970359361536,260924527776774097700046,0,0,0,controls[7]?.getD #[],stat7⟩
theorem verified7 : entry7.Verified := ⟨row7,stat7_valid,gap7,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry8 : Entry := ⟨398643289017923970359361536,398945520472827627653038080,252898204793201904406179,0,0,0,controls[8]?.getD #[],stat8⟩
theorem verified8 : entry8.Verified := ⟨row8,stat8_valid,gap8,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry9 : Entry := ⟨398945520472827627653038080,399247751927731284946714624,244933861331120721812108,0,0,0,controls[9]?.getD #[],stat9⟩
theorem verified9 : entry9.Verified := ⟨row9,stat9_valid,gap9,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry10 : Entry := ⟨399247751927731284946714624,399549983382634942240391168,237031435549841487161187,0,0,0,controls[10]?.getD #[],stat10⟩
theorem verified10 : entry10.Verified := ⟨row10,stat10_valid,gap10,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry11 : Entry := ⟨399549983382634942240391168,399852214837538599534067712,229190865647691680346200,0,0,0,controls[11]?.getD #[],stat11⟩
theorem verified11 : entry11.Verified := ⟨row11,stat11_valid,gap11,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry12 : Entry := ⟨399852214837538599534067712,400154446292442256827744256,221412089862244367560282,0,0,0,controls[12]?.getD #[],stat12⟩
theorem verified12 : entry12.Verified := ⟨row12,stat12_valid,gap12,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry13 : Entry := ⟨400154446292442256827744256,400456677747345914121420800,213695046470545520849342,0,0,0,controls[13]?.getD #[],stat13⟩
theorem verified13 : entry13.Verified := ⟨row13,stat13_valid,gap13,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry14 : Entry := ⟨400456677747345914121420800,400758909202249571415097344,206039687599144821289442,0,0,0,controls[14]?.getD #[],stat14⟩
theorem verified14 : entry14.Verified := ⟨row14,stat14_valid,gap14,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry15 : Entry := ⟨400758909202249571415097344,401061140657153228708773888,198446038591758795106198,0,0,0,controls[15]?.getD #[],stat15⟩
theorem verified15 : entry15.Verified := ⟨row15,stat15_valid,gap15,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry16 : Entry := ⟨401061140657153228708773888,401363372112056886002450432,190913956593466709379057,0,0,0,controls[16]?.getD #[],stat16⟩
theorem verified16 : entry16.Verified := ⟨row16,stat16_valid,gap16,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry17 : Entry := ⟨401363372112056886002450432,401665603566960543296126976,183443358631445797077748,0,0,0,controls[17]?.getD #[],stat17⟩
theorem verified17 : entry17.Verified := ⟨row17,stat17_valid,gap17,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry18 : Entry := ⟨401665603566960543296126976,401967835021864200589803520,176034185338645494889194,0,0,0,controls[18]?.getD #[],stat18⟩
theorem verified18 : entry18.Verified := ⟨row18,stat18_valid,gap18,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def entry19 : Entry := ⟨401967835021864200589803520,402270066476767857883480064,168686375615641358086896,0,0,0,controls[19]?.getD #[],stat19⟩
theorem verified19 : entry19.Verified := ⟨row19,stat19_valid,gap19,fun h => False.elim (Nat.not_lt_zero 0 h)⟩
def block : List VerifiedEntry := [⟨entry0,verified0⟩,⟨entry1,verified1⟩,⟨entry2,verified2⟩,⟨entry3,verified3⟩,⟨entry4,verified4⟩,⟨entry5,verified5⟩,⟨entry6,verified6⟩,⟨entry7,verified7⟩,⟨entry8,verified8⟩,⟨entry9,verified9⟩,⟨entry10,verified10⟩,⟨entry11,verified11⟩,⟨entry12,verified12⟩,⟨entry13,verified13⟩,⟨entry14,verified14⟩,⟨entry15,verified15⟩,⟨entry16,verified16⟩,⟨entry17,verified17⟩,⟨entry18,verified18⟩,⟨entry19,verified19⟩]
end Bohr135.Axis.Raw.Batch04
