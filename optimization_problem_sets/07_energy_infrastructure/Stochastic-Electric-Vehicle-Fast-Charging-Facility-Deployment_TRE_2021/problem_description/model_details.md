# Fast-charging station deployment under uncertain traffic and driving range

A transport planner must choose station locations and charger counts on a road network shared by electric and gasoline vehicles. Opening a station incurs a fixed cost. Each charger incurs an installation cost and can reduce the time drivers spend at the station. A location also affects which journeys an electric vehicle can complete within the permitted battery-depletion risk. The planner values the time of all road users and the carbon monoxide emitted by gasoline vehicles.

Tran, Keyvan-Ekbatani, Ngoduy and Watling formulate this decision as a bilevel problem in *Stochasticity and Environmental Cost Inclusion for Electric Vehicles Fast-Charging Facility Deployment* (2021), equation (23). Given a deployment and its available paths, travellers' equilibrium determines mean path flows. Those flows determine congestion, gasoline traffic and charging arrivals. The planner minimizes opening and equipment costs, the value of road and station time, and gasoline CO costs over deployments and qualifying equilibrium flows. Station time includes waiting and charging. Travellers use path availability and perceived road time for route choice. The paper treats station waiting as insignificant for that choice.

The main capacity row limits chargers at each node. Appendix A supplies the discrete count domain used in planning, and Table C.6 reports integer plans.

An electric vehicle starts fully charged. The stations used along its route divide the journey into segments that share the same realization of full-charge range. For each enabled path, the range distribution function evaluated at the length of the longest segment must not exceed the given risk threshold.
