# On-time arrival in a transit network

A passenger starts at a specified origin station with zero elapsed wait and must reach the designated destination station by a given deadline. Time is continuous and arrival at the deadline counts as on time. Station entry is independent of the service schedule. Waiting and ride times have known continuous distributions. Simultaneous arrivals have probability zero. Only the first arrival of each candidate line during a station visit is eligible.

At each vehicle arrival the passenger may board, alight or continue waiting along the available links, using only observed history. These decisions take no time. Declining a line removes it for that station visit, while the clocks of the other lines keep running from the original entry time. A ride goes to a unique specified successor and resets the station wait to zero.

The candidate lines have independent waiting clocks. For each pending line, the remaining wait has the residual distribution conditional on no arrival since station entry. Find an adaptive policy maximizing the probability of arrival by the deadline and its on-time probability.
